module

public import E36.MoreSDP
public import E36.MoreCor
public import E36.MoreBridge
public import E36.MoreSplit

/-!
# E36, more: the main theorems

One theorem per statement of version 2, at the end of `E36/Defs.lean`: the value
`E(U) = E_Sep(U) = 2 log₂ κ₁(U)` with `κ₁` as defined in the paper (both suprema attained),
Lemma 1, the atomic norm and its unit ball, the maximum in Eq. (kappa), the attainment on pure
product inputs with `d_{A'} = d_A`, `d_{B'} = d_B`, Eq. (Qextension), the split reference in
Eq. (stmap), Eq. (rankone), Theorem 1 (`‖Q_{U,V}‖_◇ = κ₁(U) κ₁(V)`) with its maximizers, the
diamond identity `‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇ = κ₁(U)²`, the tightness of Campbell's stabilized dual
bound, the semidefinite program of Appendix C, the corollaries of the Discussion (operator Schmidt
rank bound, multiplicativity, additivity, submultiplicativity, subadditivity, fixed ancillary
dimensions, pure-state resource independence at all fixed ancillary dimensions) and the bridges
(local unitary invariance, local isometries, basis independence, transpose convention,
`‖M‖₁ = Re Tr √(M† M)` with `CFC.sqrt`). The theorems `gammaAdGamma_eq` and `two_mul_logb_eq` are
helpers.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-- `Γ_B ∘ Ad_U ∘ Γ_B` is `Q_{U,U}`. -/
theorem gammaAdGamma_eq {A B : Type*} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ) :
    gammaAdGamma U = qMap U U :=
  rfl

/-- `2 log₂ x = log₂ x²`. -/
theorem two_mul_logb_eq (x : ℝ) : 2 * Real.logb 2 x = Real.logb 2 (x ^ 2) := by
  rw [Real.logb_pow]
  norm_num

/-- **Lemma 1.** -/
theorem lemma1 : Lemma1 := by
  intro m n hm hn K
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact lemma1_general K

/-- **Eq. (atomic).** -/
theorem atomicNorm : AtomicNorm := by
  intro m n hm _ ψ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact atomicNorm_general ψ

/-- **The unit ball of the atomic norm.** -/
theorem unitBall : UnitBall := by
  intro m n hm hn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨unitBall_vector, unitBall_matrix⟩

/-- **Eq. (pureLN).** -/
theorem pureLN : PureLN :=
  fun _ _ ψ _ => logNegativity_vecMulVec_star ψ

/-- **Eq. (kappa) and Appendix B.** -/
theorem kappaMaximum : KappaMaximum := by
  intro dA dB hA hB U
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  refine ⟨fun a' b' ha' hb' => ?_, isGreatest_kappa1 U, (inducedNuclearNorm_ancillas_eq U).symm⟩
  have : Nonempty (Fin a') := ⟨⟨0, ha'⟩⟩
  have : Nonempty (Fin b') := ⟨⟨0, hb'⟩⟩
  exact (lemma1_general (withAncillas U (Fin a') (Fin b'))).1

/-- **Bounds on `κ₁`.** -/
theorem kappaBounds : KappaBounds := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  simpa only [Fintype.card_fin] using kappa1_bounds hU

/-- **Theorem 2, Eq. (main).** -/
theorem capacityValue : CapacityValue := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  refine ⟨?_, ?_, (assistedCapacity_eq hU).trans (capacity_eq hU).symm, capacity_eq hU⟩
  · rw [capacity_eq hU]
    exact isGreatest_separableValues hU
  · rw [assistedCapacity_eq hU]
    exact isGreatest_assistedGains hU

/-- **Eq. (Qextension).** -/
theorem qExtension : QExtension :=
  fun _ _ a' b' U V Z => tensorId_qMap_regroup U V (Fin a') (Fin b') Z

/-- **Splitting the reference.** -/
theorem splitReference : SplitReference :=
  fun _ _ Φ => splitReference_general Φ

/-- **Eq. (rankone).** -/
theorem rankOne : RankOne :=
  fun _ _ x y => traceNorm_partialTranspose_vecMulVec x y

/-- **Theorem 1.** -/
theorem factorization : Factorization := by
  intro dA dB hA hB U V
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  obtain ⟨hbdd, hval⟩ := diamondNorm_qMap U V
  refine ⟨hbdd, hval, ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
    obtain ⟨c, d, hc, hd, hcd⟩ := exists_kappa1_attained V
    refine ⟨a, c, star d, star b, ?_, ?_⟩
    · rw [← partialTranspose_rankOne_product]
      exact traceNorm_partialTranspose_rankOne_unit ha hb hc hd
    · rw [← partialTranspose_rankOne_product, traceNorm_tensorId_rankOne, hab, hcd, hval]
  · rintro rfl
    obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
    have hb' : ∑ j, ‖star b j‖ ^ 2 = 1 := by simpa only [Pi.star_apply, norm_star] using hb
    refine ⟨a, star b, ha, hb', ?_, ?_⟩
    · rw [productState_eq_vecMulVec]
      refine traceNorm_vecMulVec_unit ?_ ?_
      · rw [sum_norm_sq_prod, ha, hb', one_mul]
      · simp only [Pi.star_apply, norm_star]
        exact (sum_norm_sq_prod a (star b)).trans (by rw [ha, hb', one_mul])
    · rw [← partialTranspose_productState, productState_eq_vecMulVec, traceNorm_tensorId_rankOne,
        hab, hval]

/-- **Theorem 2, Eq. (diamond).** -/
theorem diamondIdentity : DiamondIdentity := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  obtain ⟨hbdd, hval⟩ := diamondNorm_qMap U U
  rw [gammaAdGamma_eq]
  refine ⟨hbdd, by rw [hval, sq], ?_⟩
  rw [hval, ← sq, ← two_mul_logb_eq, capacity_eq hU]

/-- **Theorem 2, attainment.** -/
theorem attainment : Attainment := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
  have hσ : productState a b ∈ Separable (Fin dA × Fin dA) (Fin dB × Fin dB) :=
    subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩
  have hb' : ∑ j, ‖star b j‖ ^ 2 = 1 := by simpa only [Pi.star_apply, norm_star] using hb
  have hlog : logNegativity (withAncillas U (Fin dA) (Fin dB) * productState a b *
      (withAncillas U (Fin dA) (Fin dB))ᴴ) = capacity U := by
    rw [logNegativity_conj_productState, hab, capacity_eq hU]
  refine ⟨a, b, ha, hb, ?_, hlog, ?_, partialTranspose_productState a b, ?_, ?_⟩
  · rw [coeffMatrix_withAncillas_mulVec, hab]
  · rw [hlog, logNegativity_of_mem_separable hσ, sub_zero, capacity_eq hU,
      assistedCapacity_eq hU]
  · rw [partialTranspose_productState, productState_eq_vecMulVec]
    refine traceNorm_vecMulVec_unit ?_ ?_
    · rw [sum_norm_sq_prod, ha, hb', one_mul]
    · simp only [Pi.star_apply, norm_star]
      exact (sum_norm_sq_prod a (star b)).trans (by rw [ha, hb', one_mul])
  · rw [gammaAdGamma_eq, productState_eq_vecMulVec, traceNorm_tensorId_rankOne, hab,
      (diamondNorm_qMap U U).2]

/-- **Campbell's stabilized dual bound is tight.** -/
theorem campbellTight : CampbellTight := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := campbellTight_general hU
  exact ⟨h1, h2, h3, h4, exists_campbell_maximizer U⟩

/-- **Fixed ancillary dimensions.** -/
theorem fixedAncillas : FixedAncillas := by
  intro dA dB hA hB U hU a' b' ha' hb'
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  have h1 : Fintype.card (Fin dA) ≤ a' := by rw [Fintype.card_fin]; exact ha'
  have h2 : Fintype.card (Fin dB) ≤ b' := by rw [Fintype.card_fin]; exact hb'
  exact ⟨isGreatest_separableValuesAt hU h1 h2, isGreatest_assistedGainsAt hU h1 h2⟩

/-- **Pure-state gains at fixed ancillary dimensions.** -/
theorem pureFixedAncillas : PureFixedAncillas := by
  intro dA dB hA hB U hU a' b' ha' hb'
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  exact isGreatest_pureGainsAt hU ha' hb'

/-- **Pure-state resource independence at all fixed ancillary dimensions.** -/
theorem pureResourceIndependence : PureResourceIndependence := by
  intro dA dB hA hB U hU a' b' ha' hb'
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  exact pureResourceIndependence_general hU ha' hb'

/-- **Appendix C, Eq. (sdp).** -/
theorem sdpCharacterization : SDPCharacterization := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  rw [gammaAdGamma_eq]
  have hg : IsGreatest (sdpValues (qMap U U)) (kappa1 U ^ 2) :=
    ⟨sdp_value_attained U, by rintro r ⟨W, τ, h, rfl⟩; exact sdp_value_le U h⟩
  refine ⟨fun W τ h => trace_mul_im_eq_zero (choi_isHermitian U) h.2.2.1, hg, ?_, ?_⟩
  · rw [hg.csSup_eq, ← two_mul_logb_eq, capacity_eq hU]
  · rw [hg.csSup_eq, ← two_mul_logb_eq, assistedCapacity_eq hU]

/-- **Eq. (rankbound).** -/
theorem rankBound : RankBound := by
  intro dA dB hA hB U hU
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  simpa only [Fintype.card_fin] using rankBound_general hU

/-- **Multiplicativity of `κ₁`.** -/
theorem kappaMultiplicative : KappaMultiplicative := by
  intro a₁ b₁ a₂ b₂ h₁ h₂ h₃ h₄ U V
  have : Nonempty (Fin a₁) := ⟨⟨0, h₁⟩⟩
  have : Nonempty (Fin b₁) := ⟨⟨0, h₂⟩⟩
  have : Nonempty (Fin a₂) := ⟨⟨0, h₃⟩⟩
  have : Nonempty (Fin b₂) := ⟨⟨0, h₄⟩⟩
  exact kappa1_tensorGate U V

/-- **Eq. (add).** -/
theorem additivity : Additivity := by
  intro a₁ b₁ a₂ b₂ h₁ h₂ h₃ h₄ U hU V hV
  have : Nonempty (Fin a₁) := ⟨⟨0, h₁⟩⟩
  have : Nonempty (Fin b₁) := ⟨⟨0, h₂⟩⟩
  have : Nonempty (Fin a₂) := ⟨⟨0, h₃⟩⟩
  have : Nonempty (Fin b₂) := ⟨⟨0, h₄⟩⟩
  have hUV := tensorGate_mem_unitaryGroup hU hV
  refine ⟨?_, ?_, additivity_general hU hV⟩
  · rw [assistedCapacity_eq hUV]
    exact isGreatest_assistedGains hUV
  · rw [capacity_eq hUV]
    exact isGreatest_separableValues hUV

/-- **Submultiplicativity of `κ₁`.** -/
theorem kappaSubmultiplicative : KappaSubmultiplicative := by
  intro dA dB hA hB U V
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  exact kappa1_mul_le U V

/-- **Subadditivity.** -/
theorem subadditivity : Subadditivity := by
  intro dA dB hA hB U hU V hV
  have : Nonempty (Fin dA) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin dB) := ⟨⟨0, hB⟩⟩
  exact subadditivity_general hU hV

/-- **Local unitary invariance.** -/
theorem localUnitaryInvariance : LocalUnitaryInvariance :=
  fun _ _ _ _ _ _ ρ _ hu _ hw => traceNorm_partialTranspose_kron_conj hu hw ρ

/-- **Local isometries.** -/
theorem localIsometryInvariance : LocalIsometryInvariance := by
  intro X Y X' Y' _ _ _ _ _ _ _ _ V W hV hW ψ
  exact localIsometry_general hV hW ψ

/-- **Independence of the local bases.** -/
theorem basisIndependence : BasisIndependence :=
  fun _ _ _ _ _ _ ρ _ hu _ hw => traceNorm_partialTranspose_basis hu hw ρ

/-- **The transpose convention.** -/
theorem transposeConvention : TransposeConvention :=
  fun _ _ _ _ _ _ ρ => traceNorm_partialTransposeA ρ

/-- **The trace norm is `Re Tr √(M† M)`.** -/
theorem traceNormCFC : TraceNormCFC :=
  fun _ _ _ _ _ M => traceNorm_eq_trace_cfc_sqrt M

end E36
