module

public import E36.Crossed

/-!
# E36: prior entanglement does not raise the log-negativity entangling capacity (the proof)

The theorem `resourceIndependence` proves the statement of `E36.Defs`. The claimed solution is due
to Tommaso Brambilla and Paolo Perinotti, "Prior Entanglement Cannot Enhance Logarithmic-Negativity
Generation" (arXiv:2612.17726v1, Theorem 2). The proof here follows a simplified version of their
route. The paper writes `Γ(U Γ(Z) V†)` as `U ⊗ V̄` acting on two copies across a crossed cut, so a
second, complex-conjugated copy of the gate handles the factor `K†` on the right. Here the bound
for multiplication by `K` on the left is proved once, and taking adjoints gives it for `K†` on the
right (`ProductBound.traceNorm_mul_conjTranspose_le`). The theorem is the equality of the two
capacities. The paper's formula `2 log₂ κ₁(U)` for their common value and its attainment on a
product input are proved in version 2 of this package (`E36.capacityValue` and `E36.attainment` in
`E36/MainMore.lean`), with the paper's other results.

* `E36.Pure`: if `κ` bounds `‖M‖₁` for the coefficient matrices `M` of all vectors `(U ⊗ 1)(a ⊗ b)`
  with unit vectors `a`, `b`, then `U ⊗ 1` raises the trace norm of any coefficient matrix by at
  most the factor `κ`.
* `E36.Crossed`: hence `‖(K ρ Kᴴ)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁` for `K = U ⊗ 1` and every matrix `ρ`.
* This file: every net gain is therefore at most `2 log₂ κ`. If `c` is the supremum over separable
  inputs, then `κ = 2 ^ (c / 2)` is such a bound, because a product input yields `2 log₂ ‖M‖₁ ≤ c`.
  So every net gain is at most `c`. Conversely a separable input has logarithmic negativity zero, so
  its value is itself a net gain. The sum of the absolute values of the entries of `U`, plus one, is
  another admissible `κ`, which shows that both suprema are finite.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### Density operators and separable states -/

/-- The projector on a unit vector has trace one. -/
theorem dotProduct_star_eq_one {Z : Type*} [Fintype Z] {c : Z → ℂ} (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    c ⬝ᵥ star c = 1 := by
  have h : c ⬝ᵥ star c = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, hc, Complex.ofReal_one]

/-- A standard basis vector is a unit vector. -/
theorem sum_norm_sq_single {Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z) :
    ∑ i, ‖(Pi.single z 1 : Z → ℂ) i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z) fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, norm_zero, sq, zero_mul]]
  rw [Pi.single_eq_same, norm_one, one_pow]

/-- The projector on `a ⊗ b` is the Kronecker product of the projectors on `a` and `b`. -/
theorem productState_eq_kronecker {X Y : Type*} (a : X → ℂ) (b : Y → ℂ) :
    productState a b = vecMulVec a (star a) ⊗ₖ vecMulVec b (star b) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [productState, vecMulVec_apply, kroneckerMap_apply, of_apply, Pi.star_apply, star_mul']
  ring

section States

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Separable states are density operators. -/
theorem isDensity_of_mem_separable {σ : Matrix (X × Y) (X × Y) ℂ} (h : σ ∈ Separable X Y) :
    IsDensity σ := by
  have hc : Convex ℝ {ρ : Matrix (X × Y) (X × Y) ℂ | IsDensity ρ} := by
    intro ρ hρ τ hτ s t hs ht hst
    refine ⟨(hρ.1.smul hs).add (hτ.1.smul ht), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hρ.2, hτ.2, ← add_smul, hst, one_smul]
  refine convexHull_min ?_ hc h
  rintro ρ ⟨a, b, ha, hb, rfl⟩
  rw [productState_eq_kronecker]
  refine ⟨(posSemidef_vecMulVec_self_star a).kronecker (posSemidef_vecMulVec_self_star b), ?_⟩
  rw [trace_kronecker, trace_vecMulVec, trace_vecMulVec, dotProduct_star_eq_one ha,
    dotProduct_star_eq_one hb, one_mul]

/-- The partial transpose of a separable state is separable: it replaces each `b` by its complex
conjugate. -/
theorem partialTranspose_mem_separable {σ : Matrix (X × Y) (X × Y) ℂ} (h : σ ∈ Separable X Y) :
    partialTranspose σ ∈ Separable X Y := by
  have hs : Separable X Y ⊆ {σ | partialTranspose σ ∈ Separable X Y} := by
    refine convexHull_min ?_ fun ρ hρ τ hτ s t hs ht hst =>
      (convex_convexHull ℝ _) hρ hτ hs ht hst
    rintro ρ ⟨a, b, ha, hb, rfl⟩
    refine subset_convexHull ℝ _ ⟨a, star b, ha, by simpa using hb, ?_⟩
    ext p q
    simp only [partialTranspose, productState, of_apply, star_mul', Pi.star_apply, star_star]
    ring
  exact hs h

variable [DecidableEq X] [DecidableEq Y]

/-- Separable states have logarithmic negativity zero. -/
theorem logNegativity_of_mem_separable {σ : Matrix (X × Y) (X × Y) ℂ} (h : σ ∈ Separable X Y) :
    logNegativity σ = 0 := by
  have hd := isDensity_of_mem_separable (partialTranspose_mem_separable h)
  rw [logNegativity, traceNorm_posSemidef hd.1, hd.2, Complex.one_re, Real.logb_one]

/-- The partial transpose of a density operator has trace one, hence trace norm at least one. -/
theorem one_le_traceNorm_partialTranspose {ρ : Matrix (X × Y) (X × Y) ℂ} (h : IsDensity ρ) :
    1 ≤ traceNorm (partialTranspose ρ) := by
  have h1 : (partialTranspose ρ).trace = 1 := h.2
  have h2 := norm_trace_mul_le (isContraction_of_mem_unitaryGroup (one_mem _)) (partialTranspose ρ)
  rwa [one_mul, h1, norm_one] at h2

end States

/-! ### Unitarity of `U ⊗ 1` -/

/-- `K` is the Kronecker product `U ⊗ 1`, with the tensor factors reordered. -/
theorem withAncillas_eq_kronecker {A B A' B' : Type*} [DecidableEq A'] [DecidableEq B']
    (U : Matrix (A × B) (A × B) ℂ) :
    withAncillas U A' B' = (U ⊗ₖ (1 : Matrix (A' × B') (A' × B') ℂ)).submatrix
      (Equiv.prodProdProdComm A A' B B') (Equiv.prodProdProdComm A A' B B') := by
  ext ⟨⟨a, a'⟩, b, b'⟩ ⟨⟨c, c'⟩, d, d'⟩
  simp [withAncillas, Matrix.one_apply, kroneckerMap_apply]

section Unitary

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

/-- `K = U ⊗ 1` is an isometry when `U` is unitary. -/
theorem withAncillas_conjTranspose_mul_self {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) :
    (withAncillas U A' B')ᴴ * withAncillas U A' B' = 1 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  rw [withAncillas_eq_kronecker, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, hU, conjTranspose_one, one_mul, one_kronecker_one,
    submatrix_one_equiv]

/-- The gate maps density operators to density operators. -/
theorem IsDensity.conj {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    {ρ : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ} (h : IsDensity ρ) :
    IsDensity (withAncillas U A' B' * ρ * (withAncillas U A' B')ᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [trace_mul_cycle, withAncillas_conjTranspose_mul_self hU, one_mul, h.2]

end Unitary

/-! ### The two capacities -/

/-- The value of a separable input is its net gain, because the input has no negativity. -/
theorem separableValues_subset_assistedGains {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (U : Matrix (A × B) (A × B) ℂ) : separableValues U ⊆ assistedGains U := by
  rintro r ⟨a', b', σ, hσ, rfl⟩
  exact ⟨a', b', σ, isDensity_of_mem_separable hσ, by
    rw [logNegativity_of_mem_separable hσ, sub_zero]⟩

/-- There is a separable input as soon as both local spaces are nonzero. -/
theorem separableValues_nonempty {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ) :
    (separableValues U).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨j⟩ := ‹Nonempty B›
  exact ⟨_, 1, 1, productState (Pi.single (i, 0) 1) (Pi.single (j, 0) 1),
    subset_convexHull ℝ _ ⟨_, _, sum_norm_sq_single _, sum_norm_sq_single _, rfl⟩, rfl⟩

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A bound `κ` on product vectors bounds every net gain by `2 log₂ κ`, whatever the prior
entanglement. -/
theorem ProductBound.gain_le {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    {κ : ℝ} (hκ : 0 < κ) (h : ProductBound U κ) {r : ℝ} (hr : r ∈ assistedGains U) :
    r ≤ 2 * Real.logb 2 κ := by
  obtain ⟨a', b', ρ, hρ, rfl⟩ := hr
  have h0 := zero_lt_one.trans_le (one_le_traceNorm_partialTranspose hρ)
  have h1 := zero_lt_one.trans_le (one_le_traceNorm_partialTranspose (hρ.conj hU))
  have h2 := Real.logb_le_logb_of_le one_lt_two h1 (h.traceNorm_conj_le hκ.le ρ)
  rw [Real.logb_mul (pow_pos hκ 2).ne' h0.ne', Real.logb_pow, Nat.cast_ofNat] at h2
  exact sub_le_iff_le_add.2 h2

/-- The net gains are bounded above, uniformly in the ancillas and the input. -/
theorem bddAbove_assistedGains {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    BddAbove (assistedGains U) := by
  have h0 : 0 ≤ ∑ p, ∑ q, ‖U p q‖ :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => norm_nonneg _
  have h : ProductBound U (∑ p, ∑ q, ‖U p q‖ + 1) := fun E F _ _ _ _ a b ha hb =>
    (productBound_sum_norm U E F a b ha hb).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨_, fun r hr => h.gain_le hU (add_pos_of_nonneg_of_pos h0 one_pos) hr⟩

/-- No net gain exceeds an upper bound of the values of separable inputs. -/
theorem mem_upperBounds_assistedGains {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) {c : ℝ} (hc : c ∈ upperBounds (separableValues U)) :
    c ∈ upperBounds (assistedGains U) := by
  intro r hr
  have h := (productBound_of_mem_upperBounds hc).gain_le hU (Real.rpow_pos_of_pos two_pos _) hr
  rw [Real.logb_rpow two_pos (by norm_num)] at h
  linarith

/-- **OQM E36, resource independence.** For every bipartite unitary of every finite dimension, prior
entanglement does not raise the entangling capacity measured by the logarithmic negativity. -/
theorem resourceIndependence : ResourceIndependence := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  have hsub := separableValues_subset_assistedGains U
  have hne := separableValues_nonempty U
  have hbdd := bddAbove_assistedGains hU
  refine ⟨⟨hne, hbdd.mono hsub⟩, ⟨hne.mono hsub, hbdd⟩, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.mono hsub) (mem_upperBounds_assistedGains hU fun r hr =>
      le_csSup (hbdd.mono hsub) hr)
  · exact csSup_le_csSup hbdd hne hsub

end E36
