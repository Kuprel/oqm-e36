module

public import E36.MoreDiamond
public import E36.MoreBall

/-!
# E36, more: the split reference, Campbell's dual bound, and fixed ancillary dimensions

*Splitting the reference.* Relabelling the reference system of `Φ ⊗ id_R` by a bijection, or
regrouping the factors of `(AB)(A'B')` into `(AA')(BB')`, does not change the trace norm of
inputs and outputs, so the sets of quotients agree (`traceRatios_tensorId_eq`,
`traceRatios_tensorIdSplit`). With `Fin a' × Fin b' ≃ Fin (a' b')` and `Fin m × Fin 1 ≃ Fin m`, the
values `‖Φ ⊗ id_m‖` and the values with a split reference form the same set
(`splitReference_general`).

*Campbell's dual bound.* For a density operator `ρ`, the crossed-cut bound of Theorem 1 gives
`‖Q_{K,K}(ρ)‖₁ ≤ κ₁(U)² ‖ρ‖₁ = κ₁(U)²`; at `ρ = Γ_Y(σ⋆)` for the optimal pure product input
`σ⋆`, `Q_{K,K}(ρ) = Γ_Y(K σ⋆ K†)` has trace norm `κ₁(U)²` (`isGreatest_campbellDualValues`).

*Fixed ancillary dimensions.* At fixed `a'`, `b'`, the set of separable `σ` with
`‖Γ(K σ K†)‖₁ ≤ ‖L_K‖₁²` is convex and contains the pure product states (Lemma 1), so it contains
all separable states (Eq. (sepbound) at fixed dimensions, `traceNorm_conj_separable_le_at`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### Splitting the reference -/

section Split

/-- Relabelling the reference system does not change the quotients of `Φ ⊗ id`. -/
theorem traceRatios_tensorId_subset {N R R' : Type} [Fintype N] [DecidableEq N] [Fintype R]
    [Fintype R'] [DecidableEq R] [DecidableEq R'] (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (e : R' ≃ R) : traceRatios (tensorId Φ R') ⊆ traceRatios (tensorId Φ R) := by
  rintro r ⟨Z, hZ, rfl⟩
  have hZ' : Z = (Z.submatrix ((Equiv.refl N).prodCongr e).symm
      ((Equiv.refl N).prodCongr e).symm).submatrix ((Equiv.refl N).prodCongr e)
      ((Equiv.refl N).prodCongr e) := by
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  refine ⟨Z.submatrix ((Equiv.refl N).prodCongr e).symm ((Equiv.refl N).prodCongr e).symm,
    fun h0 => hZ ?_, ?_⟩
  · rw [hZ', h0, submatrix_zero]
    rfl
  · conv_lhs => rw [hZ', tensorId_submatrix]
    rw [traceNorm_submatrix_equiv, traceNorm_submatrix_equiv]

/-- Relabelling the reference system does not change the quotients of `Φ ⊗ id`. -/
theorem traceRatios_tensorId_eq {N R R' : Type} [Fintype N] [DecidableEq N] [Fintype R]
    [Fintype R'] [DecidableEq R] [DecidableEq R'] (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (e : R' ≃ R) : traceRatios (tensorId Φ R') = traceRatios (tensorId Φ R) :=
  (traceRatios_tensorId_subset Φ e).antisymm (traceRatios_tensorId_subset Φ e.symm)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- With the reference split into local ancillas `A'`, `B'`, the quotients are those of
`Φ ⊗ id_{A'B'}`. -/
theorem traceRatios_tensorIdSplit (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (A' B' : Type) [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B'] :
    traceRatios (tensorIdSplit Φ A' B') = traceRatios (tensorId Φ (A' × B')) := by
  ext r
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨Z.submatrix (regroup A B A' B') (regroup A B A' B'), fun h0 => hZ ?_, ?_⟩
    · have h : Z = (Z.submatrix (regroup A B A' B') (regroup A B A' B')).submatrix
          (regroup A B A' B').symm (regroup A B A' B').symm := by
        simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
      rw [h, h0, submatrix_zero]
      rfl
    · simp only [tensorIdSplit, traceNorm_submatrix_equiv]
  · rintro ⟨Z, hZ, rfl⟩
    have h : (Z.submatrix (regroup A B A' B').symm (regroup A B A' B').symm).submatrix
        (regroup A B A' B') (regroup A B A' B') = Z := by
      simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    refine ⟨Z.submatrix (regroup A B A' B').symm (regroup A B A' B').symm, fun h0 => hZ ?_, ?_⟩
    · rw [← h, h0, submatrix_zero]
      rfl
    · simp only [tensorIdSplit, h, traceNorm_submatrix_equiv]

/-- **Splitting the reference**: the quotients with a split reference are those of `Φ ⊗ id_m`,
`m = a' b'`; those of `Φ ⊗ id_m` are those with the reference held by Alice; so `‖Φ‖_◇` is the
supremum over split references. -/
theorem splitReference_general (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ) :
    (∀ a' b' : ℕ, traceRatios (tensorIdSplit Φ (Fin (a' + 1)) (Fin (b' + 1))) =
      traceRatios (tensorId Φ (Fin ((a' + 1) * (b' + 1))))) ∧
    (∀ m : ℕ, traceRatios (tensorId Φ (Fin (m + 1))) =
      traceRatios (tensorIdSplit Φ (Fin (m + 1)) (Fin 1))) ∧
    diamondNorm Φ =
      ⨆ d : ℕ × ℕ, inducedTraceNorm (tensorIdSplit Φ (Fin (d.1 + 1)) (Fin (d.2 + 1))) := by
  have h1 : ∀ a' b' : ℕ, traceRatios (tensorIdSplit Φ (Fin (a' + 1)) (Fin (b' + 1))) =
      traceRatios (tensorId Φ (Fin ((a' + 1) * (b' + 1)))) := fun a' b' => by
    rw [traceRatios_tensorIdSplit]
    exact traceRatios_tensorId_eq Φ finProdFinEquiv
  have h2 : ∀ m : ℕ, traceRatios (tensorId Φ (Fin (m + 1))) =
      traceRatios (tensorIdSplit Φ (Fin (m + 1)) (Fin 1)) := fun m => by
    rw [traceRatios_tensorIdSplit]
    exact (traceRatios_tensorId_eq Φ (Equiv.prodUnique (Fin (m + 1)) (Fin 1))).symm
  refine ⟨h1, h2, ?_⟩
  have hr : Set.range (fun m : ℕ => inducedTraceNorm (tensorId Φ (Fin (m + 1)))) =
      Set.range (fun d : ℕ × ℕ =>
        inducedTraceNorm (tensorIdSplit Φ (Fin (d.1 + 1)) (Fin (d.2 + 1)))) := by
    ext r
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(m, 0), ?_⟩
      show inducedTraceNorm (tensorIdSplit Φ (Fin (m + 1)) (Fin 1)) =
        inducedTraceNorm (tensorId Φ (Fin (m + 1)))
      rw [inducedTraceNorm, inducedTraceNorm, h2 m]
    · rintro ⟨⟨a, b⟩, rfl⟩
      have hn : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
      refine ⟨(a + 1) * (b + 1) - 1, ?_⟩
      show inducedTraceNorm (tensorId Φ (Fin ((a + 1) * (b + 1) - 1 + 1))) =
        inducedTraceNorm (tensorIdSplit Φ (Fin (a + 1)) (Fin (b + 1)))
      rw [inducedTraceNorm, inducedTraceNorm, traceRatios_tensorId_eq Φ (finCongr hn), h1 a b]
  show sSup (Set.range _) = sSup (Set.range _)
  rw [hr]

end Split

/-! ### Campbell's stabilized dual bound -/

section Campbell

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
/-- `Q_{K,K}(Γ_Y(σ)) = Γ_Y(K σ K†)`. -/
theorem qAnc_partialTranspose (U : Matrix (A × B) (A × B) ℂ) (A' B' : Type) [Fintype A']
    [Fintype B'] [DecidableEq A'] [DecidableEq B']
    (σ : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    qAnc U U A' B' (partialTranspose σ) =
      partialTranspose (withAncillas U A' B' * σ * (withAncillas U A' B')ᴴ) := by
  rw [qAnc, partialTranspose_partialTranspose]

variable [Nonempty A] [Nonempty B]

/-- Every value of Campbell's dual bound is at most `κ₁(U)²`. -/
theorem campbellDualValues_le (U : Matrix (A × B) (A × B) ℂ) :
    ∀ r ∈ campbellDualValues U, r ≤ kappa1 U ^ 2 := by
  rintro r ⟨a', b', ρ, hρ, rfl⟩
  have h := traceNorm_qAnc_le (productBound_kappa1 U) (productBound_kappa1 U) (kappa1_nonneg U)
    (Fin a') (Fin b') ρ
  rwa [traceNorm_posSemidef hρ.1, hρ.2, Complex.one_re, mul_one, ← sq] at h

/-- The largest value of Campbell's dual bound is `κ₁(U)²`, for every operator `U`. -/
theorem isGreatest_campbellDualValues (U : Matrix (A × B) (A × B) ℂ) :
    IsGreatest (campbellDualValues U) (kappa1 U ^ 2) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa1_attained U
  let e := (Fintype.equivFin A).symm
  let f := (Fintype.equivFin B).symm
  have hσ : productState (a ∘ (Equiv.refl A).prodCongr e) (b ∘ (Equiv.refl B).prodCongr f) ∈
      Separable (A × Fin (Fintype.card A)) (B × Fin (Fintype.card B)) :=
    subset_convexHull ℝ _ ⟨_, _, (sum_norm_sq_comp_equiv a e).trans ha,
      (sum_norm_sq_comp_equiv b f).trans hb, rfl⟩
  refine ⟨⟨Fintype.card A, Fintype.card B, _,
    isDensity_of_mem_separable (partialTranspose_mem_separable hσ), ?_⟩, campbellDualValues_le U⟩
  rw [qAnc_partialTranspose, conj_productState, traceNorm_partialTranspose_pureState,
    traceNorm_gate_comp_equiv, h]

/-- The optimal pure product input `σ⋆` with ancillas `A`, `B`: `Z = Γ_Y(σ⋆)` is a density
operator with `Γ_Y(Z) = σ⋆` and `‖Q_{K,K}(Z)‖₁ = κ₁(U)²`. -/
theorem exists_campbell_maximizer (U : Matrix (A × B) (A × B) ℂ) :
    ∃ (a : A × A → ℂ) (b : B × B → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      IsDensity (partialTranspose (productState a b)) ∧
      partialTranspose (partialTranspose (productState a b)) = productState a b ∧
      traceNorm (qAnc U U A B (partialTranspose (productState a b))) = kappa1 U ^ 2 := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa1_attained U
  have hσ : productState a b ∈ Separable (A × A) (B × B) :=
    subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩
  refine ⟨a, b, ha, hb, isDensity_of_mem_separable (partialTranspose_mem_separable hσ),
    partialTranspose_partialTranspose _, ?_⟩
  rw [qAnc_partialTranspose, conj_productState, traceNorm_partialTranspose_pureState, h]

/-- **Campbell's stabilized dual bound is tight**: for unitary `U` it is `2 log₂ κ₁(U)`, the
logarithm of `‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇`, and both capacities equal it. -/
theorem campbellTight_general {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    IsGreatest (campbellDualValues U) (kappa1 U ^ 2) ∧
      campbellDualBound U = Real.logb 2 (diamondNorm (gammaAdGamma U)) ∧
      assistedCapacity U = campbellDualBound U ∧ capacity U = campbellDualBound U := by
  have hg := isGreatest_campbellDualValues U
  have hb : campbellDualBound U = 2 * Real.logb 2 (kappa1 U) := by
    rw [campbellDualBound, hg.csSup_eq, Real.logb_pow, Nat.cast_ofNat]
  refine ⟨hg, ?_, by rw [hb, assistedCapacity_eq hU], by rw [hb, capacity_eq hU]⟩
  rw [hb, show gammaAdGamma U = qMap U U from rfl, (diamondNorm_qMap U U).2, ← sq,
    Real.logb_pow, Nat.cast_ofNat]

end Campbell

/-! ### Pure-state resource independence at fixed ancillary dimensions -/

section Fixed

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Eq. (sepbound) at fixed ancillary dimensions: a separable input gives
`‖Γ(K σ K†)‖₁ ≤ ‖L_K‖₁²`. -/
theorem traceNorm_conj_separable_le_at (U : Matrix (A × B) (A × B) ℂ) {a' b' : ℕ} (ha' : 0 < a')
    (hb' : 0 < b') [Nonempty A] [Nonempty B]
    {σ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ}
    (hσ : σ ∈ Separable (A × Fin a') (B × Fin b')) :
    traceNorm (partialTranspose (withAncillas U (Fin a') (Fin b') * σ *
      (withAncillas U (Fin a') (Fin b'))ᴴ)) ≤
      inducedNuclearNorm (withAncillas U (Fin a') (Fin b')) ^ 2 := by
  have : Nonempty (Fin a') := ⟨⟨0, ha'⟩⟩
  have : Nonempty (Fin b') := ⟨⟨0, hb'⟩⟩
  set K := withAncillas U (Fin a') (Fin b') with hK
  have hc : Convex ℝ {σ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ |
      traceNorm (partialTranspose (K * σ * Kᴴ)) ≤ inducedNuclearNorm K ^ 2} := by
    intro σ₁ h₁ σ₂ h₂ s t hs ht hst
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    have hlin : partialTranspose (K * (s • σ₁ + t • σ₂) * Kᴴ) =
        s • partialTranspose (K * σ₁ * Kᴴ) + t • partialTranspose (K * σ₂ * Kᴴ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul]
      ext p q
      rfl
    rw [hlin]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_real_smul hs, traceNorm_real_smul ht]
    nlinarith
  refine convexHull_min ?_ hc hσ
  rintro ρ ⟨a, b, ha, hb, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [hK, conj_productState, traceNorm_partialTranspose_pureState]
  have h1 := (lemma1_general K).2.2 ⟨a, b, ha, hb, rfl⟩
  rw [← inducedMap_vecMulVec, hK, inducedMap_withAncillas] at h1
  exact pow_le_pow_left₀ (traceNorm_nonneg _) h1 2

/-- **Pure-state resource independence at fixed ancillary dimensions**: the separable-input
capacity at `(a', b')`, mixed separable inputs included, and the largest pure-state gain are both
`2 log₂ ‖L_K‖₁`. -/
theorem pureResourceIndependence_general [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) {a' b' : ℕ} (ha' : 0 < a')
    (hb' : 0 < b') :
    IsGreatest (separableValuesAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) ∧
      IsGreatest (pureGainsAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) := by
  obtain ⟨hpure, hprod⟩ := isGreatest_pureGainsAt hU ha' hb'
  refine ⟨⟨?_, ?_⟩, hpure⟩
  · obtain ⟨a, b, ha, hb, h⟩ := hprod.1
    exact ⟨productState a b, subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩, h⟩
  · rintro r ⟨σ, hσ, rfl⟩
    have h1 := traceNorm_conj_separable_le_at U ha' hb' hσ
    have h0 := zero_lt_one.trans_le
      (one_le_traceNorm_partialTranspose ((isDensity_of_mem_separable hσ).conj hU))
    rw [logNegativity]
    calc Real.logb 2 (traceNorm (partialTranspose (withAncillas U (Fin a') (Fin b') * σ *
          (withAncillas U (Fin a') (Fin b'))ᴴ)))
        ≤ Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two h0 h1
      _ = 2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b'))) := by
          rw [Real.logb_pow, Nat.cast_ofNat]

end Fixed

end E36
