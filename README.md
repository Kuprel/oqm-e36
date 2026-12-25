# E36 · Prior entanglement does not raise the log-negativity entangling capacity of unitaries, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The theorem
`E36.resourceIndependence` states Campbell's conjecture of resource independence, entry E36 of the
Open Quantum Problems catalogue, for every bipartite unitary of every positive finite dimension,
and proves it. The package has six modules under `lean/E36`, about 1,170 lines, besides
Challenge.lean (100 lines) and Solution.lean (12 lines). It has no added axiom, no `native_decide`
and no `sorry` outside the statement file [Challenge.lean](lean/Challenge.lean). `#print axioms`
reports only `propext`, `Classical.choice` and `Quot.sound` for the theorem and for eight of its
lemmas ([output/axioms.txt](output/axioms.txt)).

The mathematics is not new. Tommaso Brambilla and Paolo Perinotti claimed the result in "Prior
Entanglement Cannot Enhance Logarithmic-Negativity Generation" (arXiv:2612.17726v1, 10 December
2026, Theorem 2), and the Lean proof follows their argument in a simplified form. What this
repository adds is a machine-checked proof of the equality of the two capacities, which is the
catalogue's question. It does not formalize the rest of their Theorem 2 (see
[Scope and caveats](#scope-and-caveats)). The catalogue entry, reviewed on 14 December 2026, lists
the statement for unitaries as not formalized in Lean, and a search of the Palomar Registry on 24
December 2026 found no entry on this problem or on the logarithmic negativity. No wider search was
made, so whether another formalization exists is unknown.

## The question

Alice holds a system A = ℂ^dA and Bob a system B = ℂ^dB, and they may use a unitary U on A ⊗ B
once. Each may also attach a local ancilla, A' and B', of any finite dimension; the gate then acts
as K = U ⊗ I_{A'B'} on AA' ⊗ BB'. Entanglement across the cut AA' : BB' is measured by the
logarithmic negativity

    E_LN(ρ) = log₂ ‖ρ^Γ‖₁,

where Γ is the partial transpose on Bob's side BB' and ‖·‖₁ is the trace norm, the sum of the
singular values. In Campbell's terms, U has two entangling capacities:

* the capacity from separable inputs, E_LN(U) = sup E_LN(KσK†), over all ancillas A', B' and all
  separable states σ of AA' : BB';
* the capacity assisted by prior entanglement, E^D_LN(U) = sup [E_LN(KρK†) − E_LN(ρ)], over all
  ancillas A', B' and all density operators ρ.

A separable input has logarithmic negativity 0, so E^D_LN(U) ≥ E_LN(U). The capacity is called
*resource independent* when equality holds: entanglement already present in the input cannot raise
the net gain. As the catalogue entry and the paper recall, this fails for the entropy of
entanglement, already for two-qubit gates.

The question belongs to the study of entangling capacities, the largest amount of entanglement one
use of a gate can create. For two-qubit gates these were studied by Kraus and Cirac (Phys. Rev. A
63, 062309 (2001)), with product inputs, and by Leifer, Henderson and Linden (Phys. Rev. A 67,
012306 (2003)), who found that prior entanglement can raise the capacity. Campbell ("Optimal
entangling capacity of dynamical processes", Phys. Rev. A 82, 042314 (2010), arXiv:1007.1445v2)
defined the two capacities used here for a channel acting on systems with local ancillas (his
Fig. 1): Eq. (1) takes the supremum over separable density matrices, Eq. (2) the supremum of the
net gain over all density matrices, and Eqs. (4) and (5), with his rescaling log₂(1 + 2E_N), give
E_LN = log₂ ‖ρ^Γ‖₁ with Γ the partial transpose on Bob's side. The Lean definitions are these, for
the channel ρ ↦ KρK†. Campbell proved resource independence of the log-negativity capacity for the
unitaries he calls basic, those with an operator Schmidt decomposition whose factors are
proportional to unitaries, which include all two-qubit gates (Theorem 3). He proved upper bounds on
the capacities of general channels (Theorems 1 and 2); the first makes the capacity based on the
logarithmic robustness resource independent for every channel (Corollary 1). In Section VII, after
finding no violation among 50 two-qutrit unitaries drawn from the Haar measure, he conjectured
E^D_LN(U) = E_LN(U) for all unitaries, and his conclusion calls settling the conjecture "an
especially interesting open problem". The extension from unitaries to all channels, which Section
VII also raises, is false: the catalogue entry cites a counterexample built from a two-qutrit
measure-and-prepare channel and formalized in Lean in the trureturing repository
([pull request #17656](https://github.com/the-omega-institute/trureturing/pull/17656)). That is a
different statement, which we did not inspect, and nothing from it is used here.

The Open Quantum Problems catalogue lists the conjecture for unitaries as entry
[E36](https://openquantumproblems.com/p/E36), "claimed solved" by the paper of Brambilla and
Perinotti, a preprint of 10 December 2026 that is not peer reviewed and mentions no formalization.
This repository checks the whole conjecture by machine, from definitions that fit in a 100-line
file; its intended readers are researchers on entanglement measures and on the entangling
capacities of gates and channels.

## The result

The statement is in [lean/E36/Defs.lean](lean/E36/Defs.lean).
[lean/Challenge.lean](lean/Challenge.lean) repeats the same definitions without change and states
the theorem:

```lean
def ResourceIndependence : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB →
    ∀ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ,
      ((separableValues U).Nonempty ∧ BddAbove (separableValues U)) ∧
      ((assistedGains U).Nonempty ∧ BddAbove (assistedGains U)) ∧
      assistedCapacity U = capacity U

theorem resourceIndependence : ResourceIndependence
```

In words: for all positive integers dA and dB and every unitary U on ℂ^dA ⊗ ℂ^dB,

1. the values E_LN(KσK†), over ancillas of every finite dimension and all separable inputs σ, form
   a nonempty set that is bounded above;
2. the net gains E_LN(KρK†) − E_LN(ρ), over ancillas of every finite dimension and all density
   operators ρ, form a nonempty set that is bounded above;
3. the suprema of the two sets are equal: E^D_LN(U) = E_LN(U).

Parts 1 and 2 make both capacities genuine least upper bounds (caveat 7 below). The proof is in
[lean/E36/Main.lean](lean/E36/Main.lean), which [lean/Solution.lean](lean/Solution.lean) imports.

## How the definitions match the catalogue entry

All definitions are in the namespace `E36`. Matrices are indexed by finite types; `A × A'` is the
index set of the tensor product of the spaces with bases `A` and `A'`.

| Catalogue entry | Lean | Remarks |
|---|---|---|
| a unitary U on ℂ^dA ⊗ ℂ^dB | `U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ`, with `0 < dA` and `0 < dB` | U*U = UU* = 1, written in the standard product basis |
| local ancillas A', B' of any finite dimensions | `Fin a'` and `Fin b'` for all `a' b' : ℕ`, quantified inside `separableValues` and `assistedGains` | every finite-dimensional ancilla is isomorphic to one of these |
| K = U ⊗ I_{A'B'} across AA' : BB' | `withAncillas U A' B'`, indexed by `(A × A') × (B × B')`: the entry at `((a, a'), (b, b'))`, `((c, c'), (d, d'))` is `U (a, b) (c, d)` if `a' = c'` and `b' = d'`, and `0` otherwise | `withAncillas_eq_kronecker` (Main.lean) proves that it is `U ⊗ₖ 1` with the factors reordered |
| the trace norm ‖M‖₁ = Tr √(M†M) | `traceNorm M`, the sum of the square roots of the eigenvalues of the Hermitian matrix `Mᴴ * M` | the sum of the singular values of `M` |
| ρ^Γ, the partial transpose on BB' | `partialTranspose ρ`, whose entry at `((x, y), (x', y'))` is `ρ (x, y') (x', y)` | transposes the whole second factor `B × B'` |
| E_LN(ρ) = log₂ ‖ρ^Γ‖₁ | `logNegativity ρ = Real.logb 2 (traceNorm (partialTranspose ρ))` | |
| density operators | `IsDensity ρ`, that is `ρ.PosSemidef ∧ ρ.trace = 1` | `Matrix.PosSemidef` is Mathlib's: Hermitian, with x* ρ x ≥ 0 for every vector x |
| separable states | `Separable X Y`, the convex hull over ℝ of the matrices `productState a b`, the projectors onto the vectors a ⊗ b with unit vectors a and b | finite convex combinations of pure product states |
| E_LN(U) | `capacity U = sSup (separableValues U)` | `separableValues U` is the set of numbers `logNegativity (K * σ * Kᴴ)` |
| E^D_LN(U) | `assistedCapacity U = sSup (assistedGains U)` | `assistedGains U` is the set of numbers `logNegativity (K * ρ * Kᴴ) - logNegativity ρ` |

## Scope and caveats

These points come mostly from the statement review and the audit described under
[How this was made](#how-this-was-made).

1. **Only the equality is proved.** The theorem is the equality E^D_LN(U) = E_LN(U), with parts 1
   and 2 above. It does not state the value 2 log₂ κ₁(U) of the capacities, their attainment on a
   pure product input with dA' = dA and dB' = dB, or the diamond-norm identity
   ‖Γ_B ∘ Ad_U ∘ Γ_B‖◇ = κ₁(U)², which are also part of Theorem 2 of Brambilla and Perinotti. Nor
   does it state their Theorem 1 (the factorization ‖Q_{U,V}‖◇ = κ₁(U) κ₁(V)), the semidefinite
   program for the capacity, or their corollaries (the bound by the operator Schmidt rank,
   additivity and subadditivity). This repository verifies Campbell's conjecture for unitaries, not
   Theorem 2 in full.
2. **Unitaries, and all ancilla dimensions at once.** The theorem is about unitaries, and both
   suprema run over all finite ancilla dimensions together. It says nothing about general channels,
   for which the catalogue entry reports that the property fails, or about ancillas of a fixed
   dimension.
3. **Dimensions.** The hypotheses 0 < dA and 0 < dB are needed: with a zero-dimensional local space
   there is no state at all, the set of separable values is empty, and the statement would be false.
   Ancillas may have dimension 0; the index set is then empty, carries no unit vector and no matrix
   of trace 1, and such ancillas contribute nothing to either set.
4. **Bases.** Matrices are written in the standard product basis, and the partial transpose is
   taken in that basis, as in the paper, which fixes a basis of B tensored with a basis of B'. The
   trace norm of the partial transpose does not depend on the choice of local bases; this standard
   fact is not proved here, and the proof does not need it.
5. **The trace norm.** Mathlib v4.37.1 has no trace norm (Schatten 1-norm) of matrices: a search
   of its source for `traceNorm`, "trace norm", "Schatten" and "nuclear" finds nothing. The package
   therefore defines it, as the sum of the square roots of the eigenvalues of Mᴴ M. The audit
   proved, in a scratch file outside this repository, that it equals the real part of the trace of
   Mathlib's square root `CFC.sqrt (Mᴴ * M)`; that file is not published, so this cannot be checked
   from the repository. The properties the proof uses (duality with contractions, the triangle
   inequality, invariance under relabelling and adjoints, the values on rank-one matrices and
   Kronecker products, the Schmidt form) are proved in [TraceNorm.lean](lean/E36/TraceNorm.lean).
6. **Order on ℂ.** `open scoped ComplexOrder` turns on Mathlib's standard partial order on ℂ
   (z ≤ w when Re z ≤ Re w and Im z = Im w), which `Matrix.PosSemidef` needs for complex matrices;
   with it, `PosSemidef` is the usual positive semidefiniteness. The package declares no instance,
   no notation and no axiom.
7. **Suprema and logarithms in Lean.** `capacity` and `assistedCapacity` are `sSup` on ℝ, which Lean
   sets to 0 for an empty set or a set that is not bounded above. The theorem proves both sets
   nonempty and bounded above, so the capacities are least upper bounds and the equality is not an
   artefact of that convention. Likewise `Real.logb 2` is defined everywhere, but every logarithm in
   the two sets is taken of a number at least 1: the partial transpose of a density operator has
   trace 1, hence trace norm at least 1 (`one_le_traceNorm_partialTranspose`), and K maps density
   operators to density operators (`IsDensity.conj`).
8. **Separable states** are finite convex combinations of pure product states. In finite
   dimensions this set is already closed, so taking its closure would change nothing; this standard
   fact is not used.
9. **Trust.** As for any Lean proof: Lean's kernel, Mathlib v4.37.1 and the three standard axioms.
   When the package is built with lake, Mathlib's compiled files come from Mathlib's cache.

## How the proof goes

Write a vector on (A × A') × (B × B') through its coefficient matrix M, with rows A × A' and
columns B × B'. Then `gate U M` ([Pure.lean](lean/E36/Pure.lean)) is the coefficient matrix of
(U ⊗ 1)|M⟩; in particular the coefficient matrix of K(a ⊗ b) is `gate U (a bᵀ)`.

**Step 1: pure inputs** ([Pure.lean](lean/E36/Pure.lean)). The partial transpose of |M⟩⟨M| is
M ⊗ Mᴴ with its columns reordered, so its trace norm is ‖M‖₁² and E_LN(|M⟩⟨M|) = 2 log₂ ‖M‖₁
(`logNegativity_pureState`). Call κ a *product bound* for U (`ProductBound U κ`) if
‖gate U (a bᵀ)‖₁ ≤ κ for all unit vectors a and b, with ancillas of every finite dimension. (By
the paper's Lemma 1, the least such κ is the paper's stabilized distortion κ₁(U); the Lean proof
never needs this.) The Schmidt form M = Σₖ sₖ uₖ vₖᵀ, with unit vectors uₖ, vₖ and weights sₖ ≥ 0
summing to ‖M‖₁, then gives ‖gate U M‖₁ ≤ κ ‖M‖₁ for every M, by linearity and the triangle
inequality (`ProductBound.traceNorm_gate_le`). Two product bounds are used:

* if c is an upper bound of the separable values, then 2^(c/2) is a product bound, because a
  product input a ⊗ b is separable and K(a ⊗ b) has logarithmic negativity
  2 log₂ ‖gate U (a bᵀ)‖₁ ≤ c (`productBound_of_mem_upperBounds`);
* the sum Σ |U_pq| of the moduli of the entries of U is a product bound
  (`productBound_sum_norm`): writing U = Σ U_pq |p₁⟩⟨q₁| ⊗ |p₂⟩⟨q₂| makes K(a ⊗ b) a combination,
  with coefficients U_pq, of product vectors whose factors have length at most 1.

**Step 2: the crossed cut** ([Crossed.lean](lean/E36/Crossed.lean)). For any matrix G on
(A × A') × (B × B'), the entry of (KG)^Γ at ((x, y), (x', y')) is the entry of KG at
((x, y'), (x', y)), so K acts on the row index x and on the column index y' of the partial
transpose. Regroup the rows (x, y) as (x.1, (x.2, y)) and the columns (x', y') as
(y'.1, (y'.2, x')) (`crossed`). Then (KG)^Γ, regrouped, is `gate U` applied to G^Γ, regrouped,
with y as an extra ancilla on Alice's side and x' as one on Bob's side
(`crossed_partialTranspose_mul`). Regrouping does not change the trace norm, so step 1 gives
‖(KG)^Γ‖₁ ≤ κ ‖G^Γ‖₁ (`ProductBound.traceNorm_mul_le`). Since (Gᴴ)^Γ = (G^Γ)ᴴ and ‖Zᴴ‖₁ = ‖Z‖₁,
the same bound holds for G K† (`ProductBound.traceNorm_mul_conjTranspose_le`), and the two
together give, for every matrix ρ and every product bound κ ≥ 0,

    ‖(KρK†)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁        (ProductBound.traceNorm_conj_le).

**Step 3: the capacities** ([Main.lean](lean/E36/Main.lean)). For a density operator ρ, the
partial transpose has trace 1, so its trace norm is at least 1, and KρK† is again a density
operator because K is unitary. Taking logarithms in step 2, every net gain is at most 2 log₂ κ for
every product bound κ > 0 (`ProductBound.gain_le`). With κ = Σ |U_pq| + 1 this bounds the net
gains (`bddAbove_assistedGains`); with κ = 2^(c/2) it shows that every upper bound c of the
separable values is an upper bound of the net gains (`mem_upperBounds_assistedGains`).
Conversely, a separable state is a density operator whose partial transpose is again separable
(each b is replaced by its complex conjugate), hence positive semidefinite with trace 1 and trace
norm 1, so its logarithmic negativity is 0 and the value of a separable input is also a net gain
(`separableValues_subset_assistedGains`). A product of basis vectors with one-dimensional
ancillas shows that the separable values are nonempty (`separableValues_nonempty`). These facts
give parts 1 to 3 (`resourceIndependence`).

**The trace norm** ([TraceNormAux.lean](lean/E36/TraceNormAux.lean),
[TraceNorm.lean](lean/E36/TraceNorm.lean)). The spectral theorem for Mᴴ M gives a singular value
decomposition (`exists_svd`), and with it the duality ‖M‖₁ = max |Tr(WM)| over the contractions W,
the matrices with WᴴW ≤ 1 (`norm_trace_mul_le`, `exists_contraction_trace_eq`). The decomposition
and duality give the triangle inequality, homogeneity, monotonicity under contractions, invariance
under unitaries, adjoints, transposes and relabelling of rows and columns, the values on rank-one
matrices (‖u vᵀ‖₁ = ‖u‖ ‖v‖) and on Kronecker products (multiplicativity), and the Schmidt form
(`exists_schmidt`). For Hermitian H, ‖H‖₁ = Σ |λᵢ|, so a positive semidefinite matrix has trace
norm equal to its trace (`traceNorm_posSemidef`). These two modules were written for OQM problem
E32 and copied here with the namespace changed: the E32 package,
[Kuprel/oqm-e32](https://github.com/Kuprel/oqm-e32), prepared for a separate Palomar submission, for a
different theorem, contains the same two files with the same statements and proofs, and its
definition of `traceNorm` is the same as here. Their variational formula for the negative part
(`exists_effect`, `neg_le_effect`) is not used here.

### Compared with the paper

* The paper's Lemma 1 (the induced nuclear norm of the action of K on coefficient matrices is
  attained on product vectors) appears as `ProductBound.traceNorm_gate_le`, proved from the Schmidt
  form for ancillas of every finite dimension. The paper's identity E_Sep(U) = 2 log₂ κ₁(U) is not
  needed: step 1 uses any upper bound c of the separable values directly.
* The proof of the paper's Theorem 1 turns Γ(K Γ(Z) L†), through a crossed vectorization, into
  K ⊗ L̄ acting on two copies of the system across a crossed cut, so that a second,
  complex-conjugated copy of the gate handles the factor L† on the right. The Lean proof moves
  only the multiplication by K on the left across the crossed cut, and obtains the multiplication
  by K† on the right by taking adjoints. The resulting inequality ‖(KρK†)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁ is, for κ = κ₁(U), the case
  L = K of the inequality in the paper's proof of Theorem 1; the Lean proof uses it for other
  product bounds κ, and the diamond norm does not appear.
* The paper bounds the capacities by 2 log₂ min(dA, dB). The Lean proof needs only some finite
  bound and uses the sum of the moduli of the entries of U.
* The attainment of the capacities on a pure product input with dA' = dA and dB' = dB, which uses
  the ancilla compression of the paper's appendix, is not needed for the equality and is not
  formalized.

The steps of the paper's own proof that the Lean proof replaces were not checked in Lean.

## Files

| File | Content |
|---|---|
| [lean/E36/Defs.lean](lean/E36/Defs.lean) | the statement: the definitions and `ResourceIndependence` |
| [lean/E36/TraceNormAux.lean](lean/E36/TraceNormAux.lean) | the singular value decomposition, from the spectral theorem |
| [lean/E36/TraceNorm.lean](lean/E36/TraceNorm.lean) | the trace norm: duality, norm properties, invariance, Schmidt form |
| [lean/E36/Pure.lean](lean/E36/Pure.lean) | pure states, the gate on coefficient matrices, product bounds |
| [lean/E36/Crossed.lean](lean/E36/Crossed.lean) | the crossed cut and ‖(KρK†)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁ |
| [lean/E36/Main.lean](lean/E36/Main.lean) | separable states, the two capacities, `resourceIndependence` |
| [lean/Challenge.lean](lean/Challenge.lean) | the definitions of Defs.lean and the theorem, with `sorry` |
| [lean/Solution.lean](lean/Solution.lean) | imports Main.lean, which proves the theorem |
| [lean/comparator.json](lean/comparator.json) | the Comparator configuration: `E36.resourceIndependence`, the three standard axioms |
| [lean/formalization.yaml](lean/formalization.yaml) | metadata: sources, scope, authorship, AI use, review |
| [lean/build.sh](lean/build.sh) | strict build, axioms and kernel replay with plain `lean` |
| [output/axioms.txt](output/axioms.txt) | the strict build and the axiom report of this version |
| [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) | Palomar's mechanical verification, started by hand |

## How to check it

**Read the statement.** [lean/Challenge.lean](lean/Challenge.lean) has 100 lines and imports only
Mathlib. It contains every definition the theorem uses, each with a docstring, and the theorem with
`sorry`.

**Build with lake.** With Lean 4.37.1 (installed through [elan](https://github.com/leanprover/elan);
`lean/lean-toolchain` selects it), run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds every
module; Challenge.lean should give one warning, "declaration uses `sorry`", and no module should
give any other message. `lake comparator`, configured by [lean/comparator.json](lean/comparator.json),
checks that the theorem `E36.resourceIndependence` of Challenge.lean is proved by the package with
the same statement and the same definitions, using no axiom other than `propext`, `Quot.sound` and
`Classical.choice`. It sandboxes the build it judges with bubblewrap (`bwrap`), which must be
installed.

**Build without lake.** [lean/build.sh](lean/build.sh) compiles every module with plain `lean`
against a prebuilt Mathlib v4.37.1, with warnings as errors (Challenge.lean may only warn about its
`sorry`), prints the axioms of the main theorem and of eight of its lemmas and fails on any other
axiom, and then replays every module in Lean's kernel with `leanchecker`. Set `LEAN` to a Lean
4.37.1 binary and `PKG` to a directory of built lake packages; the defaults are paths on the
author's build machine.

**Palomar.** The `lean/` directory follows the layout of the
[Palomar](https://palomar-registry.org) registry: Challenge.lean, Solution.lean, comparator.json
and formalization.yaml, which records the sources, the authorship and the AI use. The licence is
at the repository root. The workflow
[palomar-preflight.yml](.github/workflows/palomar-preflight.yml), started by hand, runs Palomar's
mechanical verification at the pinned PalomarSubmission commit `063828e4` on a given commit of this
repository, with project path `lean` and Comparator configuration `lean/comparator.json`.

**What has been run.** For this version, every module was compiled with plain `lean` 4.37.1 and
warnings as errors, with the binary, Mathlib build and flags that build.sh uses by default, and
`#print axioms` was run with Solution imported: [output/axioms.txt](output/axioms.txt). Lean's
structural hashes of the type and value of every package constant reached from the statement of
the theorem were computed once with Challenge imported and once with Solution imported, and they
agree. A separate agent session then checked this version again. It compiled every module from a
fresh copy of the sources with the same binary, Mathlib build and flags (Challenge.lean gave only
its `sorry` warning, the other modules no message at all), repeated the axiom check, replayed all
eight modules, Challenge and Solution included, in the kernel with the leanchecker of Lean 4.37.1,
and printed the full elaborated type and value of the 15 package constants reached from the
theorem, once with Challenge imported and once with Solution imported; the two printouts agree up
to the names of hygienic binders. All of this passed. Both comparisons are weaker checks than
Comparator's. A reviewing agent session later ran build.sh itself on a byte-identical copy of
these Lean files, and it passed. `lake build` and `lake comparator` had not been run on this
version when it was committed; Palomar's mechanical verification runs Comparator on it. The
documentation was revised after these checks; no `.lean` file was changed. The Lean 4.33.0 version
of the same proof passed a clean strict build, the axiom check and a leanchecker replay of every
module in the audit; the port to Lean 4.37.1 is described next.

## Port from Lean 4.33.0

The proof was written and audited for Lean 4.33.0 with Mathlib v4.33.0, then ported to Lean 4.37.1
and the module system. Each file now starts with `module`, imports are `public import`, and
`noncomputable section` became `@[expose] public noncomputable section`. Six lines of proof
changed. In TraceNorm.lean, the lemmas `if_true`, `if_false` and `if_neg`, deprecated in Lean
4.37.1, were replaced by `ite_true`, `ite_false` and `ite_eq_right`. In Pure.lean, `mul_le_one₀`,
deprecated in Mathlib v4.37.1, was replaced by the two steps of its own proof. In Main.lean,
`one_apply` became `Matrix.one_apply`, to avoid a clash with the root-level lemma `one_apply` of
Mathlib v4.37.1. The module docstrings of Defs.lean and Main.lean now credit Brambilla and
Perinotti and describe the route and the scope; two docstrings in Defs.lean were reflowed to keep
lines within 100 characters; and the module docstring of TraceNorm.lean, which spoke of invariance
under contractions, now speaks of monotonicity under contractions, as the audit suggested. No
definition and no theorem statement changed.

## How this was made

Claude, Anthropic's AI model, working through Claude Code under the direction of Brett Kuprel,
wrote the Lean statement, the proofs, this README and [lean/formalization.yaml](lean/formalization.yaml).
Two versions of the model took part: Claude Opus 5.6 (`claude-opus-5-6`) and Claude Opus 5.5
(`claude-opus-5-5`). The roles given below are those recorded in the session transcripts. Brett
Kuprel is the human author and maintainer of this repository.

The statement in Defs.lean was written first, by Opus 5.6 in the session that coordinated the work,
and kept fixed afterwards; the same session wrote the plan of the proof. Before any proof was
written, a separate agent session (Opus 5.6) compared the statement with the catalogue entry and
the paper and found it faithful, with the scope noted in caveat 1. Another agent session (Opus 5.6)
then wrote Pure.lean, Crossed.lean and Main.lean against the fixed statement. The trace-norm modules
were written for OQM problem E32: a first agent run (Opus 5.6) drafted the whole proof, and a second
run (Opus 5.5) corrected the proofs that did not compile, split it into two files and added
docstrings. Before any of these proofs was written, the coordinating session had fixed the
interface of TraceNorm.lean, for E32 and E36 alike: the definition `IsContraction` and 24
theorems, which are 24 of the 40 theorems of the finished TraceNorm.lean. Pure.lean, Crossed.lean
and Main.lean were written against that interface; the finished trace-norm modules were then
copied here with the namespace changed, the signatures of these 25 declarations were compared, as
text, with the planned interface, and none had changed. Another separate session (Opus 5.6)
audited the finished Lean 4.33.0 proof: a clean strict build, the axiom check, a leanchecker
replay of every module, and a comparison of every definition with the catalogue entry and the
paper. In scratch files outside
this repository, which are not published and so cannot be checked from it, the audit also proved
that both capacities are 0 for the identity, 2 log₂ d for the swap of two d-level systems and
log₂ d for the controlled shift Σₖ |k⟩⟨k| ⊗ Xᵏ on two d-level systems (1 for CNOT; this is not the
generalized controlled-NOT U_d of Campbell's Section VIII, whose capacity is 1), and that for CNOT
a Bell-state input has net gain −1, which no separable input has, so the two sets of values differ.
Agent sessions running Opus 5.5, the model the coordinating session had changed to after the plan
was written, then ported the proof to Lean 4.37.1 and the module system and wrote this README and
the metadata; the port changed no statement, and a separate session (Opus 5.5) checked it, as
described under "What has been run". After rehearsals of Palomar's editorial review, an agent
session (Opus 5.5) revised this README and the metadata, changing no `.lean` file; it read
Campbell's paper (arXiv:1007.1445v2), which the earlier sessions had known only through the
catalogue entry and Brambilla and Perinotti, and found that its Eqs. (1), (2), (4) and (5) agree
with the Lean definitions. No human expert has reviewed the statement, the proofs or this
documentation.

## Credits

* The claimed solution and the strategy of the proof are due to Tommaso Brambilla and Paolo
  Perinotti, "Prior Entanglement Cannot Enhance Logarithmic-Negativity Generation",
  arXiv:2612.17726v1 (10 December 2026), Theorems 1 and 2.
* The question, resource independence of the log-negativity capacity for all unitaries, is
  Campbell's conjecture: Earl T. Campbell, "Optimal entangling capacity of dynamical processes",
  Phys. Rev. A 82, 042314 (2010), arXiv:1007.1445v2, Section VII; the definitions of the two
  capacities are his Eqs. (1), (2), (4) and (5).
* The logarithmic negativity is due to G. Vidal and R. F. Werner, "Computable measure of
  entanglement", Phys. Rev. A 65, 032314 (2002).
* The problem statement follows entry E36 of the catalogue Open Problems in Quantum Mechanics for
  AI Agents (J.-P. Bruneton and contributors, https://openquantumproblems.com/, CC BY 4.0); the
  Lean definitions transcribe it.
* The trace-norm modules [TraceNorm.lean](lean/E36/TraceNorm.lean) and
  [TraceNormAux.lean](lean/E36/TraceNormAux.lean) were written in the same campaign for OQM
  problem E32 and are shared, with the namespace changed, with its formalization
  [Kuprel/oqm-e32](https://github.com/Kuprel/oqm-e32), which is prepared for a separate Palomar submission;
  the two theorems are different statements.
* The proof is built on Lean 4 and Mathlib.

## License

[Apache License 2.0](LICENSE), for the contents of this repository. The cited papers and the
catalogue keep their own licences.
