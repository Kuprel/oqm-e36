# E36 · Prior entanglement does not raise the log-negativity entangling capacity of unitaries, proved in Lean

**Status (version 2): proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The
theorem `E36.resourceIndependence` states Campbell's conjecture of resource independence, entry
E36 of the Open Quantum Problems catalogue, for every bipartite unitary of every positive finite
dimension, and proves it. Version 2 adds 28 theorems that state and prove the other results of the
paper that claimed the solution: the value 2 log₂ κ₁(U) of the capacities and its attainment,
Lemma 1, Theorem 1 and the diamond-norm identity, the tightness of Campbell's stabilized dual
bound, the semidefinite program, the corollaries, and five bridges between the definitions and the
physics. The package has 19 modules under `lean/E36`, about 4,470 lines, besides Challenge.lean
(781 lines) and Solution.lean (15 lines). It has no added axiom, no `native_decide` and no `sorry`
outside the statement file [Challenge.lean](lean/Challenge.lean). `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound` for each of the 29 theorems that Comparator checks
([output/axioms.txt](output/axioms.txt)).

The mathematics is not new. Tommaso Brambilla and Paolo Perinotti claimed the result in "Prior
Entanglement Cannot Enhance Logarithmic-Negativity Generation" (arXiv:2612.17726v1, 10 December
2026, Theorem 2), and the Lean proof of the equality follows their argument in a simplified form.
What this repository adds is a machine-checked proof of the equality of the two capacities, which
is the catalogue's question (version 1), and of the paper's other results (version 2; see
[Version 2: the other results of the paper](#version-2-the-other-results-of-the-paper)). The
catalogue entry, reviewed on 14 December 2026, lists the statement for unitaries as not formalized
in Lean, and a search of the Palomar Registry on 24 December 2026 found no entry on this problem or
on the logarithmic negativity. No wider search was made, so whether another formalization exists
is unknown.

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
This repository checks the whole conjecture by machine, from definitions of about 90 lines, and
the rest of the paper's results from further definitions in the same file; its intended readers
are researchers on entanglement measures and on the entangling capacities of gates and channels.

## The result

The statements are in [lean/E36/Defs.lean](lean/E36/Defs.lean).
[lean/Challenge.lean](lean/Challenge.lean) repeats the same definitions without change and states
the theorems. The first is the catalogue's question:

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

Parts 1 and 2 make both capacities genuine least upper bounds (caveat 5 below). The proof is in
[lean/E36/Main.lean](lean/E36/Main.lean), which [lean/Solution.lean](lean/Solution.lean) imports.

## Version 2: the other results of the paper

Version 2 adds 28 theorems, proved in [lean/E36/MainMore.lean](lean/E36/MainMore.lean). Each
theorem `E36.name` proves a proposition `E36.Name` stated, with a docstring that quotes the paper,
at the end of Defs.lean. In the table, E^D_LN(U) is `assistedCapacity U` and E_LN(U) is
`capacity U`, the two capacities of version 1 (the paper writes E(U) and E_Sep(U)); M_ψ is the
coefficient matrix of a vector ψ on X ⊗ Y; L_K is the map M_ψ ↦ M_{Kψ}, and ‖L_K‖₁ its norm as a
map on coefficient matrices with the trace norm; κ₁(U), the paper's stabilized distortion, is the
supremum of ‖L_{U⊗I}‖₁ over ancillas of all finite dimensions; Q_{U,V}(Z) = Γ_B(U Γ_B(Z) V†); and
‖·‖◇ is the diamond norm. Unless the row says otherwise, U is unitary, the local dimensions are
positive, and K = U ⊗ I_{A'B'}.

| Theorem | What it states | In the paper |
|---|---|---|
| `lemma1` | for every operator K on ℂ^m ⊗ ℂ^n, ‖L_K‖₁ is a maximum over the nonzero M, and equals the maximum of ‖M_{K(a⊗b)}‖₁ over unit product vectors a ⊗ b | Lemma 1 |
| `atomicNorm` | ‖M_ψ‖₁ is the least cost Σ_j \|c_j\| of a decomposition ψ = Σ_j c_j a_j ⊗ b_j with unit vectors a_j, b_j | Eq. (atomic) |
| `unitBall` | {ψ : ‖M_ψ‖₁ ≤ 1} is the convex hull of the unit product vectors, and {M : ‖M‖₁ ≤ 1} the convex hull of their coefficient matrices | p. 2 and the proof of Lemma 1 |
| `pureLN` | E_LN(\|ψ⟩⟨ψ\|) = 2 log₂ ‖M_ψ‖₁ for every unit vector ψ | Eq. (pureLN) |
| `kappaMaximum` | for every operator U, each ‖L_{U⊗I}‖₁ is a maximum, and κ₁(U) is the largest of these values, attained with dA' = dA and dB' = dB | Eq. (kappa), Appendix B |
| `kappaBounds` | 1 ≤ κ₁(U) ≤ min(dA, dB) | p. 2 |
| `capacityValue` | both capacities are maxima (the suprema are attained), E^D_LN(U) = E_LN(U), and E_LN(U) = 2 log₂ κ₁(U) | Theorem 2, Eq. (main); Eq. (sep) |
| `qExtension` | Q_{K,L} = Q_{U,V} ⊗ id_{A'B'} for K = U ⊗ I and L = V ⊗ I, with the tensor factors regrouped, for all operators U, V | Eq. (Qextension) |
| `splitReference` | for every linear map Φ, splitting the reference system of Φ ⊗ id into two local ancillas, or giving all of it to one party, gives the same sets of quotients, so ‖Φ‖◇ is also the supremum over split references | p. 3, after Eq. (stmap) |
| `rankOne` | ‖Γ_Y(\|x⟩⟨y\|)‖₁ = ‖M_x‖₁ ‖M_y‖₁ for all vectors x, y | Eq. (rankone) |
| `factorization` | for all operators U, V, the suprema defining ‖Q_{U,V}‖◇ are bounded and ‖Q_{U,V}‖◇ = κ₁(U) κ₁(V); it is attained on a rank-one product operator of unit trace norm with dA' = dA and dB' = dB, and on a pure product state when U = V | Theorem 1 |
| `diamondIdentity` | ‖Γ_B ∘ Ad_U ∘ Γ_B‖◇ = κ₁(U)² (the suprema bounded), and E_LN(U) = log₂ ‖Γ_B ∘ Ad_U ∘ Γ_B‖◇ | Theorem 2, Eq. (diamond) |
| `attainment` | a pure product input σ⋆ = \|a ⊗ b⟩⟨a ⊗ b\| with dA' = dA and dB' = dB attains κ₁(U), E_LN(U) and E^D_LN(U); Γ_Y(σ⋆) is a pure product state of unit trace norm that attains the diamond norm | Theorem 2 and its proof |
| `campbellTight` | the values in Campbell's stabilized dual bound (caveat 7) have the maximum κ₁(U)², attained at Γ_Y(σ⋆), a density operator whose partial transpose is the pure product input σ⋆; the bound, the logarithm of that maximum, equals log₂ ‖Γ_B ∘ Ad_U ∘ Γ_B‖◇ and both capacities | Discussion |
| `fixedAncillas` | at every fixed pair of ancilla dimensions dA' ≥ dA, dB' ≥ dB, the largest separable value and the largest net gain are both 2 log₂ κ₁(U) | Discussion |
| `pureFixedAncillas` | at every fixed pair of ancilla dimensions dA', dB' ≥ 1, the largest net gain over pure inputs and the largest value on pure product inputs are both 2 log₂ ‖L_K‖₁ | p. 2 and Discussion |
| `pureResourceIndependence` | at every fixed pair dA', dB' ≥ 1, the largest value over all separable inputs (mixed ones included) and the largest net gain over pure inputs are both 2 log₂ ‖L_K‖₁ | Discussion, with Eq. (sepbound) |
| `sdpCharacterization` | for Φ = Γ_B ∘ Ad_U ∘ Γ_B, the objective Tr[J(Φ) W] of the semidefinite program of Appendix C is real at feasible points, its maximum is κ₁(U)² and is attained, and both capacities are log₂ of the optimum | Appendix C, Eq. (sdp) |
| `rankBound` | 0 ≤ E^D_LN(U) ≤ log₂ r(U) ≤ 2 log₂ min(dA, dB), with r(U) the operator Schmidt rank | Eq. (rankbound) |
| `kappaMultiplicative` | κ₁(U ⊗ V) = κ₁(U) κ₁(V) for all operators U, V, with the local systems grouped | Discussion |
| `additivity` | both capacities of U ⊗ V are maxima, E^D_LN(U ⊗ V) = E^D_LN(U) + E^D_LN(V), and the same for E_LN | Eq. (add) |
| `kappaSubmultiplicative` | κ₁(UV) ≤ κ₁(U) κ₁(V) for all operators U, V on the same space | Discussion |
| `subadditivity` | E^D_LN(UV) ≤ E^D_LN(U) + E^D_LN(V), and the same for E_LN | Discussion |
| `localUnitaryInvariance` | ‖((u ⊗ w) ρ (u ⊗ w)†)^Γ‖₁ = ‖ρ^Γ‖₁ for all unitaries u, w and every matrix ρ | p. 1 |
| `localIsometryInvariance` | local isometries V ⊗ W preserve ‖M_ψ‖₁ and E_LN(\|ψ⟩⟨ψ\|), for every vector ψ | Appendix A |
| `basisIndependence` | the trace norm of the partial transpose of the matrix of ρ in any orthonormal product basis is ‖ρ^Γ‖₁ | Appendix A |
| `transposeConvention` | transposing Alice's side instead of Bob's gives the same trace norm | (a convention) |
| `traceNormCFC` | `traceNorm M` is the real part of the trace of Mathlib's square root `CFC.sqrt (Mᴴ * M)` | p. 1, ‖Z‖_{S₁} = Tr √(Z†Z) |

The two other theorems of MainMore.lean, `gammaAdGamma_eq` (Γ_B ∘ Ad_U ∘ Γ_B is Q_{U,U}, by
definition) and `two_mul_logb_eq` (2 log₂ x = log₂ x²), are helpers for these proofs and are not
compared.

## How the definitions match the catalogue entry and the paper

All definitions are in the namespace `E36`. Matrices are indexed by finite types; `A × A'` is the
index set of the tensor product of the spaces with bases `A` and `A'`. The definitions of
version 1:

| Catalogue entry | Lean | Remarks |
|---|---|---|
| a unitary U on ℂ^dA ⊗ ℂ^dB | `U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ`, with `0 < dA` and `0 < dB` | U*U = UU* = 1, written in the standard product basis |
| local ancillas A', B' of any finite dimensions | `Fin a'` and `Fin b'` for all `a' b' : ℕ`, quantified inside `separableValues` and `assistedGains` | every finite-dimensional ancilla is isomorphic to one of these |
| K = U ⊗ I_{A'B'} across AA' : BB' | `withAncillas U A' B'`, indexed by `(A × A') × (B × B')`: the entry at `((a, a'), (b, b'))`, `((c, c'), (d, d'))` is `U (a, b) (c, d)` if `a' = c'` and `b' = d'`, and `0` otherwise | `withAncillas_eq_kronecker` (Main.lean) proves that it is `U ⊗ₖ 1` with the factors reordered |
| the trace norm ‖M‖₁ = Tr √(M†M) | `traceNorm M`, the sum of the square roots of the eigenvalues of the Hermitian matrix `Mᴴ * M` | the sum of the singular values of `M`; `traceNormCFC` proves the formula Tr √(M†M) |
| ρ^Γ, the partial transpose on BB' | `partialTranspose ρ`, whose entry at `((x, y), (x', y'))` is `ρ (x, y') (x', y)` | transposes the whole second factor `B × B'` |
| E_LN(ρ) = log₂ ‖ρ^Γ‖₁ | `logNegativity ρ = Real.logb 2 (traceNorm (partialTranspose ρ))` | |
| density operators | `IsDensity ρ`, that is `ρ.PosSemidef ∧ ρ.trace = 1` | `Matrix.PosSemidef` is Mathlib's: Hermitian, with x* ρ x ≥ 0 for every vector x |
| separable states | `Separable X Y`, the convex hull over ℝ of the matrices `productState a b`, the projectors onto the vectors a ⊗ b with unit vectors a and b | finite convex combinations of pure product states |
| E_LN(U) | `capacity U = sSup (separableValues U)` | `separableValues U` is the set of numbers `logNegativity (K * σ * Kᴴ)` |
| E^D_LN(U) | `assistedCapacity U = sSup (assistedGains U)` | `assistedGains U` is the set of numbers `logNegativity (K * ρ * Kᴴ) - logNegativity ρ` |

The main definitions of version 2, which follow the paper:

| Paper | Lean | Remarks |
|---|---|---|
| the coefficient matrix M_ψ and L_K(M_ψ) = M_{Kψ} | `coeffMatrix ψ`, `inducedMap K M` | |
| ‖L_K‖₁ = max_{M≠0} ‖L_K(M)‖_{S₁}/‖M‖_{S₁}, Eq. (induced) | `inducedNuclearNorm K = sSup (nuclearRatios K)` | `lemma1` proves that the supremum is attained |
| κ₁(U) = sup_{A',B'} ‖L_{U⊗I_{A'B'}}‖₁, Eq. (kappa) | `kappa1 U = ⨆ d : ℕ × ℕ, inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2))` | for every operator U, as in the paper |
| Q_{U,V}, Eq. (Q), and Γ_B ∘ Ad_U ∘ Γ_B | `qMap U V` and `gammaAdGamma U`, linear maps | `gammaAdGamma U = qMap U U` by definition |
| Φ ⊗ id_R and the norm ‖·‖_{S₁→S₁} | `tensorId Φ R` (blockwise) and `inducedTraceNorm Ψ = sSup (traceRatios Ψ)` | |
| ‖Φ‖◇ = sup_{m≥1} ‖Φ ⊗ id_m‖_{S₁→S₁}, Eq. (stmap) | `diamondNorm Φ = ⨆ m : ℕ, inducedTraceNorm (tensorId Φ (Fin (m + 1)))` | |
| Q_{K,L} for K = U ⊗ I, L = V ⊗ I | `qAnc U V A' B'` | `tensorIdSplit` is Φ ⊗ id_{A'B'} with the reference split, regrouped by `regroup` |
| Campbell's stabilized dual bound | `campbellDualBound U = Real.logb 2 (sSup (campbellDualValues U))` | see caveat 7 |
| the capacities at fixed ancilla dimensions | `separableValuesAt`, `assistedGainsAt`, `pureGainsAt`, `pureProductValuesAt` | the sets of version 1 with a′ and b′ fixed |
| Ω, J(Φ) and the program of Appendix C | `omegaOp`, `choi`, `SdpFeasible`, `sdpValues` | the paper's primal program, with the positive semidefinite order |
| the operator Schmidt rank r(U) | `opSchmidtRank U`, the least r with U = Σ_{j<r} P_j ⊗ Q_j | |
| U ⊗ V for the cut A₁A₂ : B₁B₂ | `tensorGate U V` | local systems grouped together |
| ρ^{Γ_A} | `partialTransposeA ρ` | |

An independent agent review compared every statement of version 2 with the paper, in two rounds,
and found all of them faithful (see [How this was made](#how-this-was-made)).

## Scope and caveats

These points come mostly from the statement reviews and the audit described under
[How this was made](#how-this-was-made).

1. **Scope.** Version 1 proves the equality E^D_LN(U) = E_LN(U), with parts 1 and 2 above.
   Version 2 states and proves the other results of Brambilla and Perinotti listed in the table
   above. Two things remain outside. The identities of the paper's crossed vectorization
   (Eqs. (dket) to (cross) and (crossbound)) are internal to its proof of Theorem 1; the Lean
   proofs replace them by the crossed cut of step 2 below. Mixed-state resource independence at
   fixed ancilla dimensions below dA or dB is outside the paper's results: the paper says that its
   argument does not establish it, and `pureResourceIndependence` gives the pure-state version at
   all fixed dimensions, as the paper does. The results about gates concern unitaries, or
   arbitrary linear operators where the paper allows them, and not general channels, for which the
   catalogue entry reports that resource independence fails.
2. **Dimensions.** The hypotheses 0 < dA and 0 < dB are needed: with a zero-dimensional local space
   there is no state at all, the set of separable values is empty, and the statement would be false.
   Ancillas may have dimension 0; the index set is then empty, carries no unit vector and no matrix
   of trace 1, and such ancillas contribute nothing to either set. The theorems at fixed ancilla
   dimensions assume them positive. The theorems of version 2 are stated on `Fin m × Fin n` or
   `Fin dA × Fin dB`, which stands for any pair of spaces with chosen bases; the five bridges are
   stated for arbitrary finite index types in `Type`.
3. **Bases.** Matrices are written in the standard product basis, and the partial transpose is
   taken in that basis, as in the paper, which fixes a basis of B tensored with a basis of B'. The
   trace norm of the partial transpose does not depend on the choice of local bases
   (`basisIndependence`), nor on which party is transposed (`transposeConvention`); the proof of
   version 1 does not need these facts.
4. **The trace norm.** Mathlib v4.37.1 has no trace norm (Schatten 1-norm) of matrices: a search
   of its source for `traceNorm`, "trace norm", "Schatten" and "nuclear" finds nothing. The package
   therefore defines it, as the sum of the square roots of the eigenvalues of Mᴴ M, and
   `traceNormCFC` proves that it equals the real part of the trace of Mathlib's square root
   `CFC.sqrt (Mᴴ * M)`, taken in the Loewner order of `MatrixOrder`. The properties the proofs use
   (duality with contractions, the triangle inequality, invariance under relabelling and adjoints,
   the values on rank-one matrices and Kronecker products, the Schmidt form) are proved in
   [TraceNorm.lean](lean/E36/TraceNorm.lean).
5. **Suprema and logarithms in Lean.** `capacity` and `assistedCapacity` are `sSup` on ℝ, which Lean
   sets to 0 for an empty set or a set that is not bounded above. The theorem proves both sets
   nonempty and bounded above, so the capacities are least upper bounds and the equality is not an
   artefact of that convention. Likewise `Real.logb 2` is defined everywhere, but every logarithm in
   the two sets is taken of a number at least 1: the partial transpose of a density operator has
   trace 1, hence trace norm at least 1 (`one_le_traceNorm_partialTranspose`), and K maps density
   operators to density operators (`IsDensity.conj`). In version 2, `capacityValue` states that
   both capacities of every unitary on ℂ^dA ⊗ ℂ^dB are attained maxima, which covers their other
   occurrences (that of UV included), and `additivity` states the same for U ⊗ V; `kappaMaximum`
   states that ‖L_{U⊗I}‖₁ and κ₁(U) are attained maxima for every operator U on ℂ^dA ⊗ ℂ^dB, and
   `lemma1` the same for ‖L_K‖₁; `IsGreatest` clauses do the same for the sets at fixed ancilla
   dimensions, for Campbell's bound and for the semidefinite program; `BddAbove` clauses bound the
   suprema that define the diamond norm; and `splitReference` consists of equalities of sets. Two
   quantities are not covered in this way. κ₁(U ⊗ V) in `kappaMultiplicative` is a supremum over
   another index type; there the proved equality excludes the convention, because its right side
   is positive unless U or V is 0, and then the supremum is over the set {0}. The operator Schmidt
   rank is the infimum of a set of natural numbers that is nonempty (expand U in matrix units),
   hence a minimum; this standard fact is not stated as a theorem.
6. **Separable states** are finite convex combinations of pure product states. In finite
   dimensions this set is already closed, so taking its closure would change nothing; this standard
   fact is not used.
7. **Campbell's stabilized dual bound.** The paper names the bound without defining it. The
   definition `campbellDualBound` follows Campbell's Theorem 1, Eq. (14), for the logarithmic
   negativity, as its docstring says: the supremum of E_LN(KσK†) over the operators σ whose
   partial transpose is a density operator, with local ancillas of every finite dimension; writing
   σ = Γ_Y(ρ) gives the values ‖Γ_Y(K Γ_Y(ρ) K†)‖₁ over density operators ρ (`campbellDualValues`).
   A sentence commented out of the paper's source describes the bound in the same way. For this
   check Campbell's paper (arXiv:1007.1445v2, HTML version) was read: Theorem 1 with Eq. (14), the
   set 𝒩 = 𝒟^Γ with Γ the partial transpose over B, and Eqs. (4), (5) and (10), quoted to the
   statement review, which compared the definition with them and with that sentence.
8. **Where the statements of version 2 are.** Their definitions are at the end of
   `E36/Defs.lean`, after those of version 1, with the same text and in the same order as in
   `Challenge.lean`; `E36/DefsMore.lean` only re-exports them. Lean names an auxiliary proof inside
   a definition, such as the proof behind the numeral 2, after the first definition of the same
   file that needs it (here `E36.logNegativity._proof_1`, which later definitions reuse), and
   Comparator compares these names; so the definitions must be elaborated in one file, in the same
   order, on both sides. The fully elaborated definitions agree in both files (see
   [What has been run](#how-to-check-it)).
9. **Order on ℂ and other scoped settings.** `open scoped ComplexOrder` turns on Mathlib's
   standard partial order on ℂ (z ≤ w when Re z ≤ Re w and Im z = Im w), which `Matrix.PosSemidef`
   needs for complex matrices; with it, `PosSemidef` is the usual positive semidefiniteness.
   `open scoped Kronecker` provides the notation `⊗ₖ` for Mathlib's Kronecker product, and
   `open scoped MatrixOrder` is used only for the statement `TraceNormCFC`, where `CFC.sqrt` needs
   the Loewner order. The package declares no instance, no notation and no axiom.
10. **Trust.** As for any Lean proof: Lean's kernel, Mathlib v4.37.1 and the three standard axioms.
    When the package is built with lake, Mathlib's compiled files come from Mathlib's cache.

## How the proof goes

Write a vector on (A × A') × (B × B') through its coefficient matrix M, with rows A × A' and
columns B × B'. Then `gate U M` ([Pure.lean](lean/E36/Pure.lean)) is the coefficient matrix of
(U ⊗ 1)|M⟩; in particular the coefficient matrix of K(a ⊗ b) is `gate U (a bᵀ)`.

**Step 1: pure inputs** ([Pure.lean](lean/E36/Pure.lean)). The partial transpose of |M⟩⟨M| is
M ⊗ Mᴴ with its columns reordered, so its trace norm is ‖M‖₁² and E_LN(|M⟩⟨M|) = 2 log₂ ‖M‖₁
(`logNegativity_pureState`). Call κ a *product bound* for U (`ProductBound U κ`) if
‖gate U (a bᵀ)‖₁ ≤ κ for all unit vectors a and b, with ancillas of every finite dimension. (By
the paper's Lemma 1, the least such κ is the paper's stabilized distortion κ₁(U); the proof of the
equality never needs this.) The Schmidt form M = Σₖ sₖ uₖ vₖᵀ, with unit vectors uₖ, vₖ and
weights sₖ ≥ 0 summing to ‖M‖₁, then gives ‖gate U M‖₁ ≤ κ ‖M‖₁ for every M, by linearity and the
triangle inequality (`ProductBound.traceNorm_gate_le`). Two product bounds are used:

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
definition of `traceNorm` is the same as here. Of their variational formula for the negative part
(`exists_effect`, `neg_le_effect`), version 2 uses `exists_effect`, for the semidefinite program.

### Version 2

**Lemma 1 and κ₁** ([MoreAnalysis.lean](lean/E36/MoreAnalysis.lean),
[MoreLemma1.lean](lean/E36/MoreLemma1.lean), [MoreKappa.lean](lean/E36/MoreKappa.lean)). The
trace norm is bounded by the sum of the moduli of the entries, hence continuous, and the unit
spheres are compact, so the value on unit product vectors has a maximum; linearity of L_K and the
Schmidt form make it the largest quotient ‖L_K(M)‖₁/‖M‖₁ (`lemma1_general`), and the Schmidt form
also gives the atomic representation. For K = U ⊗ 1, a singular value decomposition of the
coefficient matrix of an ancilla vector compresses any ancilla to the local dimension by
contractions that commute with the gate (`exists_ancilla_factor`, the paper's Appendix B), so
κ₁(U) is the maximum over ancillas of the local dimensions (`kappa1_eq`, `isGreatest_kappa1`).

**The capacities** ([MoreCapacity.lean](lean/E36/MoreCapacity.lean)). κ₁(U) is a product bound,
so step 2 gives ‖(KσK†)^Γ‖₁ ≤ κ₁(U)² for every separable input and every net gain is at most
2 log₂ κ₁(U); the optimal product vector attains this value (`isGreatest_separableValues`,
`isGreatest_assistedGains`). At fixed ancilla dimensions at least the local ones, the optimal
product vector embeds by an isometry; at all fixed dimensions, the largest pure-state gain is
2 log₂ ‖L_K‖₁, attained on a product vector.

**Theorem 1 and the diamond norm** ([MoreDiamond.lean](lean/E36/MoreDiamond.lean),
[MoreSplit.lean](lean/E36/MoreSplit.lean)). Eq. (Qextension) is proved entry by entry. The
crossed-cut bounds of step 2, for the left factor K and, by adjoints, for the right factor L†, give
‖Q_{K,L}(Z)‖₁ ≤ κ₁(U) κ₁(V) ‖Z‖₁ for every Z and all ancillas. Conversely Eq. (rankone) and
Q_{K,L}(Γ_Y(|x⟩⟨y|)) = Γ_Y(|Kx⟩⟨Ly|) show that optimal product vectors for U and V attain the
bound (`diamondNorm_qMap`). The split reference follows by relabelling the reference system; for
Campbell's bound, the same crossed-cut inequality bounds every value by κ₁(U)², and Γ_Y(σ⋆)
attains it. At fixed ancilla dimensions, the separable inputs σ with ‖(KσK†)^Γ‖₁ ≤ ‖L_K‖₁² form a
convex set that contains the pure product states, hence all separable states (Eq. (sepbound)).

**The semidefinite program** ([MoreSDPAux.lean](lean/E36/MoreSDPAux.lean),
[MoreSDP.lean](lean/E36/MoreSDP.lean)). For a feasible (W, τ) and 0 < ε < 1, the perturbed
τ_ε = (ε/D) 1 + (1 − ε) τ is positive definite, τ_ε = R₀R₀ᴴ with R₀ invertible, and
F = (1 ⊗ R₀⁻¹)(1 − ε)W(1 ⊗ R₀⁻¹)ᴴ is a Hermitian contraction; then (1 − ε) Re Tr(J W) is
Tr(F X) for an output X of trace norm at most κ₁(U)², and ε → 0 gives the bound. The maximum is
attained at W = (1 ⊗ R₀)(1 − 2P)(1 ⊗ R₀)ᴴ, with P the projector on the negative part of X for the
optimal product input.

**The corollaries** ([MoreCor.lean](lean/E36/MoreCor.lean)). If U = Σ_{j<r} P_j ⊗ Q_j, every
output coefficient matrix of a product input has rank at most r, and ‖M‖₁² ≤ rank(M) ‖M‖₂² gives
κ₁(U)² ≤ r(U). Product bounds multiply under composition, which gives submultiplicativity and
subadditivity; U ⊗ V is (U ⊗ 1)(1 ⊗ V) with the inactive systems as ancillas, and the Kronecker
product of optimal outputs gives the reverse bound, hence multiplicativity and additivity.

**The unit ball and the bridges** ([MoreBall.lean](lean/E36/MoreBall.lean),
[MoreBridge.lean](lean/E36/MoreBridge.lean)). The unit ball is convex and contains the unit
product vectors; the Schmidt form and 0 = ½ (a ⊗ b) + ½ ((−a) ⊗ b) give the converse. Local
isometries act on coefficient matrices as M ↦ V M Wᵀ, with contractions on both sides. For local
unitaries, Γ((u ⊗ w) ρ (u ⊗ w)†) = (u ⊗ w̄) Γ(ρ) (u ⊗ w̄)†; ρ^{Γ_A} is the transpose of ρ^{Γ_B};
and a positive semidefinite square root S of M†M has trace norm Tr S and the same singular values
as M.

### Compared with the paper

* In the proof of the equality, the paper's Lemma 1 (the induced nuclear norm of the action of K
  on coefficient matrices is attained on product vectors) appears as
  `ProductBound.traceNorm_gate_le`, proved from the Schmidt form for ancillas of every finite
  dimension, and the paper's identity E_Sep(U) = 2 log₂ κ₁(U) is not needed: step 1 uses any upper
  bound c of the separable values directly. Version 2 proves Lemma 1 (`lemma1`) and the identity
  (`capacityValue`).
* The proof of the paper's Theorem 1 turns Γ(K Γ(Z) L†), through a crossed vectorization, into
  K ⊗ L̄ acting on two copies of the system across a crossed cut, so that a second,
  complex-conjugated copy of the gate handles the factor L† on the right. The Lean proofs move
  only the multiplication by K on the left across the crossed cut, and obtain the multiplication
  by L† on the right by taking adjoints. The resulting inequality ‖(KρK†)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁ is, for
  κ = κ₁(U), the case L = K of the inequality in the paper's proof of Theorem 1; the proof of the
  equality uses it for other product bounds κ, and version 2 proves Theorem 1 itself
  (`factorization`) with the same two one-sided bounds.
* The paper bounds the capacities by 2 log₂ min(dA, dB). The proof of the equality needs only some
  finite bound and uses the sum of the moduli of the entries of U; version 2 proves the paper's
  bounds (`kappaBounds`, `rankBound`).
* The attainment of the capacities on a pure product input with dA' = dA and dB' = dB, which uses
  the ancilla compression of the paper's Appendix B, is not needed for the equality; version 2
  proves both (`attainment`, `kappaMaximum`).

The steps of the paper's own proofs that the Lean proofs replace, chiefly the crossed
vectorization with a second, complex-conjugated copy of the gate, were not checked in Lean.

## Files

| File | Content |
|---|---|
| [lean/E36/Defs.lean](lean/E36/Defs.lean) | the statements: the definitions and `ResourceIndependence` (version 1), then the definitions and statements of version 2 |
| [lean/E36/TraceNormAux.lean](lean/E36/TraceNormAux.lean) | the singular value decomposition, from the spectral theorem |
| [lean/E36/TraceNorm.lean](lean/E36/TraceNorm.lean) | the trace norm: duality, norm properties, invariance, Schmidt form |
| [lean/E36/Pure.lean](lean/E36/Pure.lean) | pure states, the gate on coefficient matrices, product bounds |
| [lean/E36/Crossed.lean](lean/E36/Crossed.lean) | the crossed cut and ‖(KρK†)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁ |
| [lean/E36/Main.lean](lean/E36/Main.lean) | separable states, the two capacities, `resourceIndependence` |
| [lean/E36/DefsMore.lean](lean/E36/DefsMore.lean) | re-exports Defs.lean for the modules of version 2 |
| [lean/E36/MoreAnalysis.lean](lean/E36/MoreAnalysis.lean) | positivity and continuity of the trace norm, compactness of the unit spheres |
| [lean/E36/MoreLemma1.lean](lean/E36/MoreLemma1.lean) | Lemma 1, the atomic representation, the pure-state formula |
| [lean/E36/MoreKappa.lean](lean/E36/MoreKappa.lean) | κ₁(U) as a maximum over product vectors; the ancilla compression |
| [lean/E36/MoreCapacity.lean](lean/E36/MoreCapacity.lean) | the value 2 log₂ κ₁(U) of the capacities; fixed ancilla dimensions |
| [lean/E36/MoreDiamond.lean](lean/E36/MoreDiamond.lean) | Eqs. (Qextension) and (rankone), Theorem 1 |
| [lean/E36/MoreSDPAux.lean](lean/E36/MoreSDPAux.lean) | spectral facts and Choi-matrix identities for the semidefinite program |
| [lean/E36/MoreSDP.lean](lean/E36/MoreSDP.lean) | the semidefinite program of Appendix C |
| [lean/E36/MoreCor.lean](lean/E36/MoreCor.lean) | the bounds on κ₁(U), the operator Schmidt rank, (sub)multiplicativity, (sub)additivity |
| [lean/E36/MoreBridge.lean](lean/E36/MoreBridge.lean) | local unitaries, local bases, the transpose convention, the trace norm through `CFC.sqrt` |
| [lean/E36/MoreBall.lean](lean/E36/MoreBall.lean) | the unit ball of the atomic norm; local isometries |
| [lean/E36/MoreSplit.lean](lean/E36/MoreSplit.lean) | the split reference, Campbell's dual bound, separable inputs at fixed ancilla dimensions |
| [lean/E36/MainMore.lean](lean/E36/MainMore.lean) | the 28 theorems of version 2 |
| [lean/Challenge.lean](lean/Challenge.lean) | the definitions of Defs.lean and the 29 theorems, with `sorry` |
| [lean/Solution.lean](lean/Solution.lean) | imports Main.lean and MainMore.lean, which prove the theorems |
| [lean/comparator.json](lean/comparator.json) | the Comparator configuration: the 29 theorems, the three standard axioms |
| [lean/formalization.yaml](lean/formalization.yaml) | metadata: sources, scope, authorship, AI use, review |
| [lean/build.sh](lean/build.sh) | strict build, axioms and kernel replay with plain `lean` |
| [output/build.txt](output/build.txt) | the strict build of version 2 |
| [output/axioms.txt](output/axioms.txt) | the axioms of the 29 compared theorems |
| [output/replay.txt](output/replay.txt) | the clean-room check of version 2: forbidden words, strict build, axioms, kernel replay |
| [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) | Palomar's mechanical verification, started by hand |

## How to check it

**Read the statements.** [lean/Challenge.lean](lean/Challenge.lean) has 781 lines and imports only
Mathlib. It contains every definition the theorems use, each with a docstring (those of version 1
in its first 100 lines), and the 29 theorems with `sorry`.

**Build with lake.** With Lean 4.37.1 (installed through [elan](https://github.com/leanprover/elan);
`lean/lean-toolchain` selects it), run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds every
module; Challenge.lean should give 29 warnings, "declaration uses `sorry`", one per theorem, and no
module should give any other message. `lake comparator`, configured by
[lean/comparator.json](lean/comparator.json), checks that each of the 29 theorems of Challenge.lean
is proved by the package with the same statement and the same definitions, using no axiom other
than `propext`, `Quot.sound` and `Classical.choice`. It sandboxes the build it judges with
bubblewrap (`bwrap`), which must be installed.

**Build without lake.** [lean/build.sh](lean/build.sh) compiles every module with plain `lean`
against a prebuilt Mathlib v4.37.1, with warnings as errors (Challenge.lean may only warn about its
`sorry`s), prints the axioms of the 29 compared theorems and of eight lemmas of version 1 and fails
on any other axiom, and then replays every module in Lean's kernel with `leanchecker`. Set `LEAN`
to a Lean 4.37.1 binary and `PKG` to a directory of built lake packages; the defaults are paths on
the author's build machine.

**Palomar.** The `lean/` directory follows the layout of the
[Palomar](https://palomar-registry.org) registry: Challenge.lean, Solution.lean, comparator.json
and formalization.yaml, which records the sources, the authorship and the AI use. The licence is
at the repository root. The workflow
[palomar-preflight.yml](.github/workflows/palomar-preflight.yml), started by hand, runs Palomar's
mechanical verification at the pinned PalomarSubmission commit `063828e4` on a given commit of this
repository, with project path `lean` and Comparator configuration `lean/comparator.json`.

**What has been run.** For version 2, on 25 December 2026, after the last change to the `.lean`
files:

* every module was compiled in dependency order with plain `lean` 4.37.1 and warnings as errors;
* the 73 definitions of Defs.lean (12 of version 1 and 61 of version 2) were printed with
  `set_option pp.all true`, once with Challenge imported and once with `E36.Defs` imported, and the
  two printouts are identical, the names of the auxiliary proofs included; so are the printouts of
  all 90 constants of the namespace `E36` that the two modules define (the 73 definitions and 17
  auxiliary proofs), with their types and values; and the types of the 29 theorems agree with
  Challenge imported and with Solution imported;
* a clean-room script copied the `.lean` files to a new directory, searched them for forbidden
  words (the only hits are two docstrings, and their copies in Challenge.lean, that quote the
  paper's word "admit"), compiled all 21 modules with plain
  `lean -j1 -DautoImplicit=false -DwarningAsError=true` (Challenge.lean without
  `-DwarningAsError`; it printed only its 29 `sorry` warnings, and no other module printed
  anything), printed the axioms of the 29 theorems of comparator.json from a file that imports
  Solution (only `propext`, `Classical.choice` and `Quot.sound`), and replayed all 21 modules in
  the kernel with the leanchecker of Lean 4.37.1: [output/replay.txt](output/replay.txt),
  [output/build.txt](output/build.txt), [output/axioms.txt](output/axioms.txt).

These comparisons are weaker checks than Comparator's. build.sh itself, `lake build` and
`lake comparator` were not run on version 2; Palomar's mechanical verification runs Comparator on
it.

For version 1, every module was compiled with plain `lean` 4.37.1 and warnings as errors, with the
binary, Mathlib build and flags that build.sh uses by default, and `#print axioms` was run with
Solution imported. Lean's structural hashes of the type and value of every package constant
reached from the statement of the theorem were computed once with Challenge imported and once with
Solution imported, and they agree. A separate agent session then checked version 1 again. It
compiled every module from a fresh copy of the sources with the same binary, Mathlib build and
flags (Challenge.lean gave only its `sorry` warning, the other modules no message at all),
repeated the axiom check, replayed all eight modules, Challenge and Solution included, in the
kernel with the leanchecker of Lean 4.37.1, and printed the full elaborated type and value of the
15 package constants reached from the theorem, once with Challenge imported and once with Solution
imported; the two printouts agree up to the names of hygienic binders. All of this passed. A
reviewing agent session later ran build.sh itself on a byte-identical copy of the Lean files of
version 1, and it passed. The Lean 4.33.0 version of the same proof passed a clean strict build,
the axiom check and a leanchecker replay of every module in the audit; the port to Lean 4.37.1 is
described next.

## Port from Lean 4.33.0

The proof of version 1 was written and audited for Lean 4.33.0 with Mathlib v4.33.0, then ported
to Lean 4.37.1 and the module system. Each file now starts with `module`, imports are
`public import`, and `noncomputable section` became `@[expose] public noncomputable section`. Six
lines of proof changed. In TraceNorm.lean, the lemmas `if_true`, `if_false` and `if_neg`,
deprecated in Lean 4.37.1, were replaced by `ite_true`, `ite_false` and `ite_eq_right`. In
Pure.lean, `mul_le_one₀`, deprecated in Mathlib v4.37.1, was replaced by the two steps of its own
proof. In Main.lean, `one_apply` became `Matrix.one_apply`, to avoid a clash with the root-level
lemma `one_apply` of Mathlib v4.37.1. The module docstrings of Defs.lean and Main.lean now credit
Brambilla and Perinotti and describe the route and the scope; two docstrings in Defs.lean were
reflowed to keep lines within 100 characters; and the module docstring of TraceNorm.lean, which
spoke of invariance under contractions, now speaks of monotonicity under contractions, as the
audit suggested. No definition and no theorem statement changed. Version 2 was written directly
for Lean 4.37.1.

## How this was made

Claude, Anthropic's AI model, working through Claude Code under the direction of Brett Kuprel,
wrote the Lean statements, the proofs, this README and [lean/formalization.yaml](lean/formalization.yaml).
Two versions of the model took part: Claude Opus 5.6 (`claude-opus-5-6`) and Claude Opus 5.5
(`claude-opus-5-5`). The roles given below are those recorded in the session transcripts. Brett
Kuprel is the human author and maintainer of this repository.

**Version 1.** The statement in Defs.lean was written first, by Opus 5.6 in the session that
coordinated the work, and kept fixed afterwards; the same session wrote the plan of the proof.
Before any proof was written, a separate agent session (Opus 5.6) compared the statement with the
catalogue entry and the paper and found it faithful, noting that it covers the equality of the
capacities and not the rest of Theorem 2. Another agent session (Opus 5.6) then wrote Pure.lean,
Crossed.lean and Main.lean against the fixed statement. The trace-norm modules were written for
OQM problem E32: a first agent run (Opus 5.6) drafted the whole proof, and a second run (Opus 5.5)
corrected the proofs that did not compile, split it into two files and added docstrings. Before
any of these proofs was written, the coordinating session had fixed the interface of
TraceNorm.lean, for E32 and E36 alike: the definition `IsContraction` and 24 theorems, which are 24
of the 40 theorems of the finished TraceNorm.lean. Pure.lean, Crossed.lean and Main.lean were
written against that interface; the finished trace-norm modules were then copied here with the
namespace changed, the signatures of these 25 declarations were compared, as text, with the
planned interface, and none had changed. Another separate session (Opus 5.6) audited the finished
Lean 4.33.0 proof: a clean strict build, the axiom check, a leanchecker replay of every module, and
a comparison of every definition with the catalogue entry and the paper. In scratch files outside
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
with the Lean definitions.

**Version 2**, on 25 December 2026, was made by agent sessions running Opus 5.5, without changing
any definition or statement of version 1. An agent stated the paper's other results and proved
them in the new modules MoreAnalysis.lean to MainMore.lean. A separate agent session then reviewed
the new statements against the paper's source and the catalogue entry, with compiled sanity
checks, in two rounds. The first round found every statement faithful except a corner case of
`Additivity`, where boundedness of the capacity sets of U ⊗ V was not certified; the statements
were then strengthened (`IsGreatest` clauses in `CapacityValue` and `Additivity`), five were added
(`UnitBall`, `LocalIsometryInvariance`, `SplitReference`, `CampbellTight`,
`PureResourceIndependence`), and the second round found every statement faithful. A packaging
agent session (Opus 5.5) moved the new definitions, unchanged, to the end of Defs.lean in the order
of Challenge.lean (caveat 8), compared the fully elaborated definitions in both files, added the
theorems to Challenge.lean, Solution.lean and comparator.json, corrected the docstrings and this
README where the new results had made them false, extended build.sh, ran the clean-room check
recorded in output/, and updated the metadata. No human expert has reviewed the statements, the
proofs or this documentation.

## Credits

* The claimed solution and the strategy of the proof are due to Tommaso Brambilla and Paolo
  Perinotti, "Prior Entanglement Cannot Enhance Logarithmic-Negativity Generation",
  arXiv:2612.17726v1 (10 December 2026), Lemma 1, Theorems 1 and 2, the Discussion and
  Appendices A to C.
* The question, resource independence of the log-negativity capacity for all unitaries, is
  Campbell's conjecture: Earl T. Campbell, "Optimal entangling capacity of dynamical processes",
  Phys. Rev. A 82, 042314 (2010), arXiv:1007.1445v2, Section VII; the definitions of the two
  capacities are his Eqs. (1), (2), (4) and (5), and the stabilized dual bound of version 2 is his
  Theorem 1, Eq. (14), for the logarithmic negativity.
* The logarithmic negativity is due to G. Vidal and R. F. Werner, "Computable measure of
  entanglement", Phys. Rev. A 65, 032314 (2002). Their pure-state formula (Proposition 8) is proved
  again here, independently, as `pureLN`.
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
