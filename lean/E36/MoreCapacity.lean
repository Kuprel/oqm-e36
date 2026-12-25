module

public import E36.MoreKappa

/-!
# E36, more: the value `2 log₂ κ₁(U)` of the capacities, and fixed ancillary dimensions

`κ₁(U)` is a product bound (`productBound_kappa1`), so the crossed-cut inequality of `E36.Crossed`
gives `‖Γ(K σ K†)‖₁ ≤ κ₁(U)² ‖Γ(σ)‖₁ = κ₁(U)²` for every separable input, while the optimal unit
product vector, relabelled to ancillas `Fin a'`, `Fin b'`, gives the value `2 log₂ κ₁(U)`
(`isGreatest_separableValues`); every net gain is at most this value (`isGreatest_assistedGains`).
For unitary `U`, every output of a unit product vector has trace norm at least one, so
`κ₁(U) ≥ 1`. At fixed ancillary dimensions at least the local ones, the optimal product vector
embeds by an isometry (`isGreatest_separableValuesAt`); at every fixed dimensions, the largest
pure-state gain is `2 log₂ ‖L_K‖₁`, attained on a product vector (`isGreatest_pureGainsAt`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-- The partial transpose of a pure product state conjugates the second vector. -/
theorem partialTranspose_productState {X Y : Type*} (a : X → ℂ) (b : Y → ℂ) :
    partialTranspose (productState a b) = productState a (star b) := by
  ext p q
  simp only [partialTranspose, productState, of_apply, star_mul', Pi.star_apply, star_star]
  ring

/-- The norm of a product vector is the product of the norms. -/
theorem sum_norm_sq_prod {X Y : Type*} [Fintype X] [Fintype Y] (a : X → ℂ) (b : Y → ℂ) :
    ∑ p : X × Y, ‖a p.1 * b p.2‖ ^ 2 = (∑ i, ‖a i‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]

/-- A pure product state is the projector on the product vector. -/
theorem productState_eq_vecMulVec {X Y : Type*} (a : X → ℂ) (b : Y → ℂ) :
    productState a b = vecMulVec (fun p : X × Y => a p.1 * b p.2) (star fun p => a p.1 * b p.2) :=
  rfl

/-- An injective map of finite types gives an isometry `J` with `Jᴴ J = 1`. -/
theorem exists_isometry_of_injective {E E' : Type} [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] {ι : E → E'} (hι : Function.Injective ι) :
    ∃ J : Matrix E' E ℂ, Jᴴ * J = 1 := by
  refine ⟨Matrix.of fun k j => if k = ι j then 1 else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hι.eq_iff]

/-- An isometry and its adjoint are contractions. -/
theorem isContraction_of_isometry {E E' : Type} [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] {J : Matrix E' E ℂ} (hJ : Jᴴ * J = 1) :
    IsContraction J ∧ IsContraction Jᴴ := by
  have h : IsContraction J := by
    unfold IsContraction
    rw [hJ, sub_self]
    exact PosSemidef.zero
  exact ⟨h, h.conjTranspose⟩

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The logarithmic negativity of the output of a pure product input. -/
theorem logNegativity_conj_productState (U : Matrix (A × B) (A × B) ℂ) {E F : Type} [Fintype E]
    [Fintype F] [DecidableEq E] [DecidableEq F] (a : A × E → ℂ) (b : B × F → ℂ) :
    logNegativity (withAncillas U E F * productState a b * (withAncillas U E F)ᴴ) =
      2 * Real.logb 2 (traceNorm (gate U (vecMulVec a b))) := by
  rw [conj_productState, logNegativity_pureState]

/-- For a unitary gate, the output of a unit product vector has trace norm at least one. -/
theorem one_le_traceNorm_gate {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] {a : A × E → ℂ}
    {b : B × F → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    1 ≤ traceNorm (gate U (vecMulVec a b)) := by
  have hσ : productState a b ∈ Separable (A × E) (B × F) :=
    subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩
  have h1 := one_le_traceNorm_partialTranspose ((isDensity_of_mem_separable hσ).conj hU)
  rw [conj_productState, traceNorm_partialTranspose_pureState] at h1
  nlinarith [traceNorm_nonneg (gate U (vecMulVec a b))]

variable [Nonempty A] [Nonempty B]

/-- For unitary `U`, `κ₁(U) ≥ 1`. -/
theorem one_le_kappa1 {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    1 ≤ kappa1 U := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa1_attained U
  rw [← h]
  exact one_le_traceNorm_gate hU ha hb

/-- A separable input yields at most `2 log₂ κ₁(U)`, whatever the ancillas. -/
theorem logNegativity_conj_separable_le {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) {E F : Type} [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F] {σ : Matrix ((A × E) × (B × F)) ((A × E) × (B × F)) ℂ}
    (hσ : σ ∈ Separable (A × E) (B × F)) :
    logNegativity (withAncillas U E F * σ * (withAncillas U E F)ᴴ) ≤
      2 * Real.logb 2 (kappa1 U) := by
  have h1 := (productBound_kappa1 U).traceNorm_conj_le (kappa1_nonneg U) σ
  have h2 : traceNorm (partialTranspose σ) = 1 := by
    have hd := isDensity_of_mem_separable (partialTranspose_mem_separable hσ)
    rw [traceNorm_posSemidef hd.1, hd.2, Complex.one_re]
  rw [h2, mul_one] at h1
  have h0 := zero_lt_one.trans_le
    (one_le_traceNorm_partialTranspose ((isDensity_of_mem_separable hσ).conj hU))
  rw [logNegativity]
  calc Real.logb 2 (traceNorm (partialTranspose
        (withAncillas U E F * σ * (withAncillas U E F)ᴴ)))
      ≤ Real.logb 2 (kappa1 U ^ 2) := Real.logb_le_logb_of_le one_lt_two h0 h1
    _ = 2 * Real.logb 2 (kappa1 U) := by rw [Real.logb_pow, Nat.cast_ofNat]

/-- **`E_Sep(U) = 2 log₂ κ₁(U)`**, as the largest value. -/
theorem isGreatest_separableValues {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) :
    IsGreatest (separableValues U) (2 * Real.logb 2 (kappa1 U)) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa1_attained U
  let e := (Fintype.equivFin A).symm
  let f := (Fintype.equivFin B).symm
  refine ⟨⟨Fintype.card A, Fintype.card B,
    productState (a ∘ (Equiv.refl A).prodCongr e) (b ∘ (Equiv.refl B).prodCongr f),
    subset_convexHull ℝ _ ⟨_, _, (sum_norm_sq_comp_equiv a e).trans ha,
      (sum_norm_sq_comp_equiv b f).trans hb, rfl⟩, ?_⟩, ?_⟩
  · rw [logNegativity_conj_productState, traceNorm_gate_comp_equiv, h]
  · rintro r ⟨a', b', σ, hσ, rfl⟩
    exact logNegativity_conj_separable_le hU hσ

/-- **`E(U) = 2 log₂ κ₁(U)`**, as the largest net gain. -/
theorem isGreatest_assistedGains {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) :
    IsGreatest (assistedGains U) (2 * Real.logb 2 (kappa1 U)) :=
  ⟨separableValues_subset_assistedGains U (isGreatest_separableValues hU).1,
    mem_upperBounds_assistedGains hU (isGreatest_separableValues hU).2⟩

/-- `E_Sep(U) = 2 log₂ κ₁(U)`. -/
theorem capacity_eq {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    capacity U = 2 * Real.logb 2 (kappa1 U) :=
  (isGreatest_separableValues hU).csSup_eq

/-- `E(U) = 2 log₂ κ₁(U)`. -/
theorem assistedCapacity_eq {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    assistedCapacity U = 2 * Real.logb 2 (kappa1 U) :=
  (isGreatest_assistedGains hU).csSup_eq

/-! ### Fixed ancillary dimensions -/

/-- At fixed ancillary dimensions at least the local ones, the largest separable value is
`2 log₂ κ₁(U)`. -/
theorem isGreatest_separableValuesAt {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) {a' b' : ℕ} (ha' : Fintype.card A ≤ a')
    (hb' : Fintype.card B ≤ b') :
    IsGreatest (separableValuesAt U a' b') (2 * Real.logb 2 (kappa1 U)) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_kappa1_attained U
  obtain ⟨J, hJ⟩ := exists_isometry_of_injective
    ((Fin.castLE_injective ha').comp (Fintype.equivFin A).injective)
  obtain ⟨J', hJ'⟩ := exists_isometry_of_injective
    ((Fin.castLE_injective hb').comp (Fintype.equivFin B).injective)
  obtain ⟨c1, c2⟩ := isContraction_of_isometry hJ
  obtain ⟨c3, c4⟩ := isContraction_of_isometry hJ'
  have hback : ∀ {X E E' : Type} [Fintype X] [Fintype E] [Fintype E'] [DecidableEq X]
      [DecidableEq E] [DecidableEq E'] {I : Matrix E' E ℂ} (_ : Iᴴ * I = 1) (v : X × E → ℂ),
      v = ((1 : Matrix X X ℂ) ⊗ₖ Iᴴ) *ᵥ (((1 : Matrix X X ℂ) ⊗ₖ I) *ᵥ v) := by
    intro X E E' _ _ _ _ _ _ I hI v
    rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, hI, one_kronecker_one, one_mulVec]
  obtain ⟨h1, h2, h3⟩ := traceNorm_gate_transfer U c1 c2 c3 c4 rfl (hback hJ a) rfl (hback hJ' b)
  have hp : productState (((1 : Matrix A A ℂ) ⊗ₖ J) *ᵥ a) (((1 : Matrix B B ℂ) ⊗ₖ J') *ᵥ b) ∈
      Separable (A × Fin a') (B × Fin b') :=
    subset_convexHull ℝ _ ⟨_, _, h2.trans ha, h3.trans hb, rfl⟩
  refine ⟨⟨_, hp, ?_⟩, ?_⟩
  · rw [logNegativity_conj_productState, h1, h]
  · rintro r ⟨σ, hσ, rfl⟩
    exact logNegativity_conj_separable_le hU hσ

/-- At fixed ancillary dimensions at least the local ones, the largest net gain is
`2 log₂ κ₁(U)`. -/
theorem isGreatest_assistedGainsAt {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) {a' b' : ℕ} (ha' : Fintype.card A ≤ a')
    (hb' : Fintype.card B ≤ b') :
    IsGreatest (assistedGainsAt U a' b') (2 * Real.logb 2 (kappa1 U)) := by
  have hs := isGreatest_separableValuesAt hU ha' hb'
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, h⟩ := hs.1
    exact ⟨σ, isDensity_of_mem_separable hσ, by rw [logNegativity_of_mem_separable hσ, sub_zero, h]⟩
  · rintro r ⟨ρ, hρ, rfl⟩
    exact (productBound_kappa1 U).gain_le hU (zero_lt_one.trans_le (one_le_kappa1 hU))
      ⟨a', b', ρ, hρ, rfl⟩

/-- At every fixed ancillary dimensions, the largest pure-state gain and the largest value on
pure product inputs are both `2 log₂ ‖L_K‖₁`. -/
theorem isGreatest_pureGainsAt {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    {a' b' : ℕ} (ha' : 0 < a') (hb' : 0 < b') :
    IsGreatest (pureGainsAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) ∧
      IsGreatest (pureProductValuesAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) := by
  have : Nonempty (Fin a') := ⟨⟨0, ha'⟩⟩
  have : Nonempty (Fin b') := ⟨⟨0, hb'⟩⟩
  set K := withAncillas U (Fin a') (Fin b') with hK
  obtain ⟨hr, hp⟩ := lemma1_general K
  obtain ⟨⟨a, b, ha, hb, hab⟩, -⟩ := hp
  rw [← inducedMap_vecMulVec, hK, inducedMap_withAncillas] at hab
  have hpv : ∀ (a : A × Fin a' → ℂ) (b : B × Fin b' → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 →
      ∑ j, ‖b j‖ ^ 2 = 1 → traceNorm (gate U (vecMulVec a b)) ≤ inducedNuclearNorm K := by
    intro a b ha hb
    have h1 := (lemma1_general K).2.2 ⟨a, b, ha, hb, rfl⟩
    rwa [← inducedMap_vecMulVec, hK, inducedMap_withAncillas] at h1
  have hsep : logNegativity (productState a b) = 0 :=
    logNegativity_of_mem_separable (subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩)
  refine ⟨⟨⟨fun p => a p.1 * b p.2, by rw [sum_norm_sq_prod, ha, hb, one_mul], ?_⟩, ?_⟩,
    ⟨⟨a, b, ha, hb, by rw [logNegativity_conj_productState, ← hab]⟩, ?_⟩⟩
  · rw [← productState_eq_vecMulVec, hsep, sub_zero, logNegativity_conj_productState, ← hab]
  · rintro r ⟨ψ, hψ, rfl⟩
    have hd : IsDensity (vecMulVec ψ (star ψ)) :=
      ⟨posSemidef_vecMulVec_self_star ψ, by rw [trace_vecMulVec, dotProduct_star_eq_one hψ]⟩
    have hconj : K * vecMulVec ψ (star ψ) * Kᴴ = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
      rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
    have hy := one_le_traceNorm_partialTranspose hd
    have hx := one_le_traceNorm_partialTranspose (hd.conj hU)
    rw [vecMulVec_star_eq_pureState, traceNorm_partialTranspose_pureState] at hy
    rw [← hK, hconj, vecMulVec_star_eq_pureState, traceNorm_partialTranspose_pureState] at hx
    have hy1 : 1 ≤ traceNorm (coeffMatrix ψ) := by nlinarith [traceNorm_nonneg (coeffMatrix ψ)]
    have hx1 : 1 ≤ traceNorm (coeffMatrix (K *ᵥ ψ)) := by
      nlinarith [traceNorm_nonneg (coeffMatrix (K *ᵥ ψ))]
    have hne : coeffMatrix ψ ≠ 0 := by
      intro h0
      rw [h0, traceNorm_zero] at hy1
      linarith
    have hratio := hr.2 ⟨coeffMatrix ψ, hne, rfl⟩
    rw [div_le_iff₀ (zero_lt_one.trans_le hy1)] at hratio
    have h3 : inducedMap K (coeffMatrix ψ) = coeffMatrix (K *ᵥ ψ) := rfl
    rw [h3] at hratio
    have hκ : 0 < inducedNuclearNorm K := by nlinarith
    rw [hconj, logNegativity_vecMulVec_star, logNegativity_vecMulVec_star]
    have h2 := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le hx1) hratio
    rw [Real.logb_mul hκ.ne' (zero_lt_one.trans_le hy1).ne'] at h2
    linarith
  · rintro r ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    rw [logNegativity_conj_productState]
    have h1 := hpv a₁ b₁ ha₁ hb₁
    have h0 := zero_lt_one.trans_le (one_le_traceNorm_gate hU ha₁ hb₁)
    linarith [Real.logb_le_logb_of_le one_lt_two h0 h1]

end E36
