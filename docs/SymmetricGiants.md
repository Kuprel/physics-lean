# Which spherical brane waves match the traceless oscillator?

Fix \(N\ge2\). Take the [one-brane quantization](SphericalGiant.md)
and the symmetric product prescription for parallel giants of
[Biswas et al., section 6](https://arxiv.org/abs/hep-th/0606087).
Time is the common charge rotation. Allow any set \(P\) of admitted
one-brane charges in \(\{0,\ldots,N\}\). Retain every symmetric state
built from these charges, at every brane count.

The [classification](../lean/math/D3Rigidity.lean) concerns **all** vacuum-
and time-preserving complex linear maps of the indicated kind into
the [traceless matrix oscillator](OscillatorDictionary.md).

| Map sought | Necessary and sufficient condition |
|---|---|
| Isometry | \(P\subseteq\{2,\ldots,N\}\) |
| Unitary | \(P=\{2,\ldots,N\}\) |

This gives an independent reason to consider the intersection with
the [saturated scalar spectrum](../lean/math/D3Bridge.lean). The classification
is conditional on a restriction acting separately on each brane.
It leaves open constraints that couple different occupation patterns.

## From waves to the Hilbert space

1. Impose holomorphic gluing on each coordinate with the others fixed.
   [Interpolation](../lean/math/D3Product.lean) gives a unique tensor expansion.
   The iterated [product integral](../lean/math/D3ProductGram.lean) is the
   coefficient inner product in the normalized frame.
2. [Occupation counts](../lean/math/D3Counts.lean) classify permutation orbits.
   Dividing the common amplitude by the square root of the orbit size
   gives [orthonormal symmetric waves](../lean/math/D3Symmetric.lean). A
   [Fourier test](../lean/math/D3Selection.lean) on the first coordinate for
   all values of the others detects exactly the forbidden occupations.
3. Take the [Hilbert sum](../lean/math/D3Hilbert.lean) with the integrated
   product norms. [Rotation](../lean/math/D3Occupations.lean) gives total energy
   \(\sum_j j\,p_j\) for the occupation numbers \(p_j\).
   The [vacuum and single-brane states](../lean/math/D3Ground.lean) have waves
   \(1\) at zero branes and \(\sqrt{\binom Nj}\,z^j\) at one brane.

## Two different roles for the lowest charges

* At fixed slot count \(m\), the constant wave can fill unoccupied
  slots. [Erasing the fillers](../lean/math/D3Regulator.lean) embeds this space
  isometrically into the Hilbert sum on positive charges, with range
  exactly the states of at most \(m\) excitations. The embeddings
  respect time. [Truncation converges strongly](../lean/math/D3Stability.lean).
  For lightest allowed excitation \(d\) the first lost energy is
  \((m+1)d\). All states below it are exact and at that energy one
  unit vector is lost completely.
* Counting the constant wave as an independent excitation would
  duplicate the vacuum. In the positive space, charge one gives a
  [separate oscillator](../lean/math/D3Center.lean) with additive energy.
  Its vacuum factor is exactly the space selected by the scalar test.
  For any proposed isometry retaining charge one, the fixed unit
  one-brane wave gives a [time-intertwining error](../lean/math/D3Mismatch.lean)
  of norm \(\sqrt2\) somewhere in the first period, even if the map
  moves the vacuum. Charge zero has the same obstruction for a
  vacuum-preserving map.
* Once these two charges are excluded, [omitting any other species](../lean/math/D3Rigidity.lean)
  loses a dimension or more at its energy. The reverse time comparison
  then has an error of norm \(\sqrt2\) for some unit vector at that energy.

## What the positive result matches

The [dictionary](../lean/math/D3Dictionary.lean) uses the normalized
single-particle trace, orthogonal to multitraces, as the chosen
elementary partner of each one-brane state of charge \(2,\ldots,N\).
It matches all matrix units between these states and the vacuum and
all corresponding smooth compact time sources. Both zero-source
amplitudes equal one. The [checks](../lean/checks/CheckGiants.lean) apply
the comparison predicate from U23.

The transition probes do not reach the whole space from the vacuum.
The unitary on higher-dimensional energy blocks uses a choice of
basis. The proof does not identify the physical giant operator with
a projected single trace, derive a microscopic gauge constraint, or
construct the full interacting theories required by [U23](../todo.txt).
