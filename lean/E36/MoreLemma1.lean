module

public import E36.MoreAnalysis

/-!
# E36, more: Lemma 1, the atomic representation and the pure-state formula

For an arbitrary operator `K` on `X ⊗ Y`, the map `L_K` on coefficient matrices is linear, so the
Schmidt form `M = ∑ s_k u_k v_kᵀ` gives `‖L_K(M)‖₁ ≤ κ ‖M‖₁` as soon as `κ` bounds `L_K` on
rank-one matrices of unit vectors (`traceNorm_inducedMap_le`). The value on product vectors is a
continuous function on a compact product of unit spheres, so it has a maximum; that maximum is the
largest quotient `‖L_K(M)‖₁/‖M‖₁` (`lemma1_general`, the paper's Lemma 1). The triangle inequality
and the Schmidt form give the atomic representation of the trace norm (`atomicNorm_general`), and
the partial transpose of a pure state gives `E_LN(|ψ⟩⟨ψ|) = 2 log₂ ‖M_ψ‖₁`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- `L_K` on the coefficient matrix of a product vector. -/
theorem inducedMap_vecMulVec (K : Matrix (X × Y) (X × Y) ℂ) (a : X → ℂ) (b : Y → ℂ) :
    inducedMap K (vecMulVec a b) = coeffMatrix (K *ᵥ fun p => a p.1 * b p.2) :=
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- `L_K` is linear. -/
theorem inducedMap_sum_smul {ι : Type*} [Fintype ι] (K : Matrix (X × Y) (X × Y) ℂ) (s : ι → ℂ)
    (M : ι → Matrix X Y ℂ) : inducedMap K (∑ k, s k • M k) = ∑ k, s k • inducedMap K (M k) := by
  ext x y
  simp only [inducedMap, coeffMatrix, of_apply, mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-- A bound on product vectors bounds `L_K` everywhere, by the Schmidt form. -/
theorem traceNorm_inducedMap_le {K : Matrix (X × Y) (X × Y) ℂ} {κ : ℝ}
    (h : ∀ (a : X → ℂ) (b : Y → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 → ∑ j, ‖b j‖ ^ 2 = 1 →
      traceNorm (inducedMap K (vecMulVec a b)) ≤ κ)
    (M : Matrix X Y ℂ) : traceNorm (inducedMap K M) ≤ κ * traceNorm M := by
  rcases isEmpty_or_nonempty X with h0 | h0
  · rw [Subsingleton.elim (inducedMap K M) 0, Subsingleton.elim M 0, traceNorm_zero, mul_zero]
  · obtain ⟨s, u, v, hs, hu, hv, hM, hsum⟩ := exists_schmidt M
    calc traceNorm (inducedMap K M)
        = traceNorm (∑ k, (s k : ℂ) • inducedMap K (vecMulVec (u k) (v k))) := by
          rw [← inducedMap_sum_smul, ← hM]
      _ ≤ ∑ k, traceNorm ((s k : ℂ) • inducedMap K (vecMulVec (u k) (v k))) :=
          traceNorm_sum_le _ _
      _ = ∑ k, s k * traceNorm (inducedMap K (vecMulVec (u k) (v k))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hs k)]
      _ ≤ ∑ k, s k * κ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h _ _ (hu k) (hv k)) (hs k)
      _ = κ * traceNorm M := by rw [← Finset.sum_mul, hsum, mul_comm]

/-- The value on product vectors depends continuously on the two vectors. -/
theorem continuous_productValue (K : Matrix (X × Y) (X × Y) ℂ) :
    Continuous fun p : (X → ℂ) × (Y → ℂ) => traceNorm (inducedMap K (vecMulVec p.1 p.2)) := by
  refine continuous_traceNorm.comp (continuous_matrix fun x y => ?_)
  simp only [inducedMap, coeffMatrix, of_apply, mulVec, dotProduct, vecMulVec_apply]
  fun_prop

/-- Some pair of unit vectors maximizes the value on product vectors. -/
theorem exists_optimal_product (K : Matrix (X × Y) (X × Y) ℂ) [Nonempty X] [Nonempty Y] :
    ∃ (a : X → ℂ) (b : Y → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      ∀ (a' : X → ℂ) (b' : Y → ℂ), ∑ i, ‖a' i‖ ^ 2 = 1 → ∑ j, ‖b' j‖ ^ 2 = 1 →
        traceNorm (inducedMap K (vecMulVec a' b')) ≤ traceNorm (inducedMap K (vecMulVec a b)) := by
  obtain ⟨i⟩ := ‹Nonempty X›
  obtain ⟨j⟩ := ‹Nonempty Y›
  have hc := (isCompact_unitVectors X).prod (isCompact_unitVectors Y)
  have hne : ({a : X → ℂ | ∑ i, ‖a i‖ ^ 2 = 1} ×ˢ {b : Y → ℂ | ∑ j, ‖b j‖ ^ 2 = 1}).Nonempty :=
    ⟨(Pi.single i 1, Pi.single j 1), sum_norm_sq_single i, sum_norm_sq_single j⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := hc.exists_isMaxOn hne (continuous_productValue K).continuousOn
  exact ⟨a, b, ha, hb, fun a' b' ha' hb' => isMaxOn_iff.1 hmax (a', b') ⟨ha', hb'⟩⟩

/-- **Lemma 1** for an arbitrary operator `K`: the largest quotient `‖L_K(M)‖₁/‖M‖₁` exists and
equals the largest value on product vectors. -/
theorem lemma1_general (K : Matrix (X × Y) (X × Y) ℂ) [Nonempty X] [Nonempty Y] :
    IsGreatest (nuclearRatios K) (inducedNuclearNorm K) ∧
      IsGreatest (productValues K) (inducedNuclearNorm K) := by
  obtain ⟨a, b, ha, hb, hmax⟩ := exists_optimal_product K
  have hg : IsGreatest (nuclearRatios K) (traceNorm (inducedMap K (vecMulVec a b))) := by
    refine ⟨⟨vecMulVec a b, vecMulVec_ne_zero_of_unit ha hb, ?_⟩, ?_⟩
    · rw [traceNorm_vecMulVec_unit ha hb, div_one]
    · rintro r ⟨M, hM, rfl⟩
      rw [div_le_iff₀ (traceNorm_pos hM)]
      exact traceNorm_inducedMap_le hmax M
  have he : inducedNuclearNorm K = traceNorm (inducedMap K (vecMulVec a b)) := hg.csSup_eq
  rw [he]
  refine ⟨hg, ⟨a, b, ha, hb, rfl⟩, ?_⟩
  rintro r ⟨a', b', ha', hb', rfl⟩
  exact hmax a' b' ha' hb'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The coefficient matrix of a combination of product vectors. -/
theorem coeffMatrix_sum_smul {k : ℕ} (coef : Fin k → ℂ) (a : Fin k → X → ℂ) (b : Fin k → Y → ℂ) :
    coeffMatrix (∑ j, coef j • fun p : X × Y => a j p.1 * b j p.2) =
      ∑ j, coef j • vecMulVec (a j) (b j) := by
  ext x y
  simp [coeffMatrix, Matrix.sum_apply, Finset.sum_apply, vecMulVec_apply]

/-- **Eq. (atomic)** for arbitrary finite types: the trace norm of `M_ψ` is the least cost of a
decomposition of `ψ` into unit product vectors. -/
theorem atomicNorm_general [Nonempty X] (ψ : X × Y → ℂ) :
    IsLeast (atomicCosts ψ) (traceNorm (coeffMatrix ψ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, u, v, hs, hu, hv, hM, hsum⟩ := exists_schmidt (coeffMatrix ψ)
    let e := Fintype.equivFin Y
    refine ⟨Fintype.card Y, fun j => (s (e.symm j) : ℂ), fun j => u (e.symm j),
      fun j => v (e.symm j), fun j => hu _, fun j => hv _, ?_, ?_⟩
    · funext p
      have h1 := congrFun (congrFun hM p.1) p.2
      simp only [coeffMatrix, of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul] at h1
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1]
      exact (Equiv.sum_comp e.symm fun k => (s k : ℂ) * (u k p.1 * v k p.2)).symm
    · rw [← hsum]
      refine Eq.trans ?_ (Equiv.sum_comp e.symm fun k => ‖(s k : ℂ)‖).symm
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hs k)]
  · rintro c ⟨k, coef, a, b, ha, hb, rfl, rfl⟩
    rw [coeffMatrix_sum_smul]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [traceNorm_smul, traceNorm_vecMulVec_unit (ha j) (hb j), mul_one]

/-- The projector on `ψ` is the pure state of the coefficient matrix of `ψ`. -/
theorem vecMulVec_star_eq_pureState {X' Y' : Type*} (ψ : X' × Y' → ℂ) :
    vecMulVec ψ (star ψ) = pureState (coeffMatrix ψ) := by
  ext p q
  rfl

/-- **Eq. (pureLN)**: `E_LN(|ψ⟩⟨ψ|) = 2 log₂ ‖M_ψ‖₁`. -/
theorem logNegativity_vecMulVec_star (ψ : X × Y → ℂ) :
    logNegativity (vecMulVec ψ (star ψ)) = 2 * Real.logb 2 (traceNorm (coeffMatrix ψ)) := by
  rw [vecMulVec_star_eq_pureState, logNegativity_pureState]

end E36
