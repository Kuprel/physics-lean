# Hawking–Page action and latent heat

The [classical saddles](../../../math/BTZ.lean) have
\(ds^2=f\,d\tau^2+dr^2/f+r^2d\phi^2\), with \(f=(r^2+d)/L^2\).
Set \((d,r_{\min})=(-p^2,p)\) for BTZ and \((L^2,0)\) for
[global AdS](../../../math/AdSVacuumEnergy.lean). At temperature \(T\)
smoothness gives \(p=2\pi L^2 T\), \(\beta=1/T\).

At cutoff \(R>p\), match the angular radii and the proper time
circumferences by using period
\(\beta_0=\beta\sqrt{(R^2-p^2)/(R^2+L^2)}\) for thermal AdS.
[BTZAction](../../../math/BTZAction.lean) evaluates the Einstein bulk
term with scalar curvature \(-6/L^2\) and the outer Gibbons–Hawking term
with \(\sqrt h\,K=\sqrt f\,\partial_R(R\sqrt f)\). The lower endpoint
is smooth in each saddle. Any common intrinsic counterterm depending
on the rectangular torus cancels exactly. The regulated difference is
\[
 \Delta I_R=\frac{\beta}{4GL^2}
 \left[\sqrt{(R^2-p^2)(R^2+L^2)}-R^2\right].
\]
Rationalizing the difference gives a continuous function of \(R^{-2}\)
at zero, with limit \(\beta(L^2-p^2)/(8GL^2)\) for the action difference.
Multiplying by \(T\) gives the same free energy gap as the thermodynamic
calculation. The unique crossing is \(p=L\), \(T_c=1/(2\pi L)\).
Both \(T_c\Delta S\) and the energy jump give \(1/(4G)\) with
\(\hbar=k_B=1\).
