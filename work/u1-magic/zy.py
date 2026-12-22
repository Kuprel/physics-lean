"""Numerical search for a four-party state violating the quantum Zhang-Yeung
inequality (U2):  2I(A:B|C) + I(A:C|B) + I(B:C|A) + I(A:B|D) + I(C:D) - I(A:B) >= 0.

Minimise R = ZY / I(A:B) over rho_ABCD = M M^dag / tr, M complex (d x r).
A negative minimum (beyond numerical error) would be a counterexample.
"""
import itertools, sys, time
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
dims = tuple(int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "2,2,2,2").split(","))
restarts = int(sys.argv[3]) if len(sys.argv) > 3 else 50
rank = int(sys.argv[4]) if len(sys.argv) > 4 else int(np.prod(dims))
D = int(np.prod(dims))
A, B, C, Dp = 0, 1, 2, 3

def coeffs():
    c = {}
    def add(S, v):
        S = frozenset(S)
        if S: c[S] = c.get(S, 0) + v
    def I(a, b, cond=()):
        add(set(cond) | {a}, 1); add(set(cond) | {b}, 1); add(set(cond), -1); add(set(cond) | {a, b}, -1)
    I(A, B, (C,)); I(A, B, (C,))
    I(A, C, (B,)); I(B, C, (A,)); I(A, B, (Dp,)); I(C, Dp)
    # minus I(A:B)
    add({A}, -1); add({B}, -1); add({A, B}, 1)
    return {k: v for k, v in c.items() if v != 0}

ZYC = coeffs()
IAB = {frozenset({A}): 1, frozenset({B}): 1, frozenset({A, B}): -1}
SUBSETS = sorted(set(ZYC) | set(IAB), key=lambda s: (len(s), sorted(s)))

def ptrace(rho, keep):
    n = len(dims)
    t = rho.reshape(dims + dims)
    # trace out parties not in keep
    cur = list(range(n))
    for p in sorted(set(range(n)) - set(keep), reverse=True):
        i = cur.index(p)
        t = np.trace(t, axis1=i, axis2=i + len(cur))
        cur.pop(i)
    d = int(np.prod([dims[p] for p in cur]))
    return t.reshape(d, d), cur

def embed(G, keep):
    """G acts on parties keep (sorted); return G (x) I on the full space, in party order."""
    n = len(dims)
    rest = [p for p in range(n) if p not in keep]
    dk = [dims[p] for p in keep]; dr = [dims[p] for p in rest]
    full = np.kron(G, np.eye(int(np.prod(dr)) if dr else 1))
    order = list(keep) + rest
    full = full.reshape(dk + dr + dk + dr)
    perm = [order.index(p) for p in range(n)]
    full = full.transpose(perm + [n + q for q in perm])
    return full.reshape(D, D)

def ent_and_grad(rho):
    vals, grads = {}, {}
    for S in SUBSETS:
        keep = sorted(S)
        r, _ = ptrace(rho, keep)
        w, V = np.linalg.eigh((r + r.conj().T) / 2)
        w = np.clip(w, 1e-300, None)
        vals[S] = float(-(w * np.log(w)).sum())
        L = (V * np.log(w)) @ V.conj().T
        grads[S] = embed(-L - np.eye(r.shape[0]), keep)
    return vals, grads

def objective(x):
    M = (x[:D * rank] + 1j * x[D * rank:]).reshape(D, rank)
    tau = np.real(np.trace(M @ M.conj().T))
    rho = M @ M.conj().T / tau
    vals, grads = ent_and_grad(rho)
    zy = sum(v * vals[S] for S, v in ZYC.items())
    iab = sum(v * vals[S] for S, v in IAB.items())
    Gz = sum(v * grads[S] for S, v in ZYC.items())
    Gi = sum(v * grads[S] for S, v in IAB.items())
    eps = 1e-12
    R = zy / (iab + eps)
    G = (Gz * (iab + eps) - zy * Gi) / (iab + eps) ** 2
    G = (G + G.conj().T) / 2
    Gp = G - np.real(np.trace(G @ rho)) * np.eye(D)
    gM = 2 * (Gp @ M) / tau
    return R, np.concatenate([gM.real.ravel(), gM.imag.ravel()]), zy, iab

def f(x):
    R, g, _, _ = objective(x)
    return R, g

def main():
  best = (np.inf, None)
  t0 = time.time()
  for k in range(restarts):
      x0 = rng.normal(size=2 * D * rank)
      # random sparsity / low-rank-ish starts help explore boundary states
      if k % 3 == 1:
          x0 *= rng.random(2 * D * rank) < 0.3
          if not x0.any(): x0[0] = 1
      res = minimize(f, x0, jac=True, method="L-BFGS-B", options={"maxiter": 3000, "ftol": 1e-15, "gtol": 1e-12})
      R, _, zy, iab = objective(res.x)
      if R < best[0]:
          best = (R, res.x)
      print(f"restart {k}: R={R:.3e} ZY={zy:.3e} I(A:B)={iab:.3e} best={best[0]:.3e}", flush=True)
  print("dims", dims, "rank", rank, "best R", best[0], "time", time.time() - t0)
  np.save(f"zy_best_{'x'.join(map(str,dims))}_{rank}.npy", best[1])

if __name__ == '__main__':
    main()
