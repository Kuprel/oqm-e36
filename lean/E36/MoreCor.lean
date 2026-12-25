module

public import E36.MoreCapacity

/-!
# E36, more: the corollaries of the Discussion

* Operator Schmidt rank. If `U = ∑_{j < r} P_j ⊗ Q_j`, the output coefficient matrix of a product
  input factors through `ℂ^r`, so it has rank at most `r`; with `‖M‖₁² ≤ rank M ‖M‖₂²` and
  `‖M‖₂ ≤ 1` (a unitary on a unit vector) this gives `κ₁(U)² ≤ r(U)`. Expanding `U` in matrix units
  of either party gives `r(U) ≤ min(d_A, d_B)²`.
* Submultiplicativity. `(U V) ⊗ 1 = (U ⊗ 1)(V ⊗ 1)`, so product bounds multiply
  (`ProductBound.mul`), and `κ₁(U V) ≤ κ₁(U) κ₁(V)`.
* Multiplicativity. `U ⊗ V = (U ⊗ 1)(1 ⊗ V)` after grouping the local systems, and `U ⊗ 1` acts
  as `U` with the second system added to the ancillas, so `κ₁(U ⊗ V) ≤ κ₁(U) κ₁(V)`. Conversely the
  product of optimal inputs gives the Kronecker product of the optimal outputs, whose trace norm
  is the product (`traceNorm_kronecker`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### Trace norm and rank -/

/-- `‖M‖₁² ≤ rank(M) ‖M‖₂²`, by Cauchy-Schwarz over the nonzero singular values. -/
theorem traceNorm_sq_le_rank_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : traceNorm M ^ 2 ≤ M.rank * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hH := isHermitian_conjTranspose_mul_self M
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := eigenvalues_conjTranspose_mul_self_nonneg M
  have h1 : ∑ i, ∑ j, ‖M i j‖ ^ 2 = ∑ i, hH.eigenvalues i := by
    have h := hH.trace_eq_sum_eigenvalues
    have h2 : (Mᴴ * M).trace = ∑ j, ∑ i, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']
    rw [h2] at h
    have h3 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re] at h3
    rw [Finset.sum_comm]
    exact h3
  have hrank : (M.rank : ℝ) = ((Finset.univ.filter fun i => hH.eigenvalues i ≠ 0).card : ℝ) := by
    rw [← rank_conjTranspose_mul_self M, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h2 : traceNorm M =
      ∑ i ∈ Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0), √(hH.eigenvalues i) := by
    change ∑ i, √(hH.eigenvalues i) = _
    refine (Finset.sum_filter_of_ne (p := fun i => hH.eigenvalues i ≠ 0)
      fun i _ hi h0 => hi ?_).symm
    rw [h0, Real.sqrt_zero]
  rw [h2, h1, hrank]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc ∑ i ∈ Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0), √(hH.eigenvalues i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0), hH.eigenvalues i :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hnn i)
    _ ≤ ∑ i, hH.eigenvalues i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hnn i

/-- With `U = ∑_{j < r} P_j ⊗ Q_j`, the output coefficient matrix of a product input has rank at
most `r`. -/
theorem rank_gate_vecMulVec_le {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {r : ℕ} (P : Fin r → Matrix A A ℂ) (Q : Fin r → Matrix B B ℂ) (a : A × E → ℂ)
    (b : B × F → ℂ) : (gate (∑ j, P j ⊗ₖ Q j) (vecMulVec a b)).rank ≤ r := by
  have h : gate (∑ j, P j ⊗ₖ Q j) (vecMulVec a b) =
      (Matrix.of fun (x : A × E) (j : Fin r) => ∑ p, P j x.1 p * a (p, x.2)) *
      (Matrix.of fun (j : Fin r) (y : B × F) => ∑ q, Q j y.1 q * b (q, y.2)) := by
    ext x y
    simp only [gate, of_apply, Matrix.mul_apply, Matrix.sum_apply, kroneckerMap_apply,
      vecMulVec_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A unitary maps a unit product vector to a vector of norm at most one. -/
theorem sum_norm_sq_gate_le {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] {a : A × E → ℂ}
    {b : B × F → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    ∑ x, ∑ y, ‖gate U (vecMulVec a b) x y‖ ^ 2 ≤ 1 := by
  rw [← inducedMap_withAncillas]
  have hW := (isContraction_of_isometry (withAncillas_conjTranspose_mul_self (A' := E) (B' := F)
    hU)).1
  have h : ∑ i, ‖(withAncillas U E F *ᵥ fun p : (A × E) × (B × F) => a p.1 * b p.2) i‖ ^ 2 ≤
      ∑ p : (A × E) × (B × F), ‖a p.1 * b p.2‖ ^ 2 := hW.sum_norm_sq_mulVec_le _
  rw [sum_norm_sq_prod, ha, hb, one_mul, Fintype.sum_prod_type] at h
  exact h

/-- `κ₁(U)² ≤ r` for every expansion of a unitary `U` into `r` product operators. -/
theorem kappa1_sq_le_of_eq_sum [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) {r : ℕ} (P : Fin r → Matrix A A ℂ)
    (Q : Fin r → Matrix B B ℂ) (h : U = ∑ j, P j ⊗ₖ Q j) : kappa1 U ^ 2 ≤ r := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
  rw [← hab]
  refine (traceNorm_sq_le_rank_mul _).trans ?_
  have h1 := sum_norm_sq_gate_le hU ha hb
  have h2 : ((gate U (vecMulVec a b)).rank : ℝ) ≤ r := by
    rw [h]
    exact_mod_cast rank_gate_vecMulVec_le P Q a b
  have h3 : 0 ≤ ∑ x, ∑ y, ‖gate U (vecMulVec a b) x y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (r : ℝ) * 1 := mul_le_mul h2 h1 h3 (Nat.cast_nonneg _)
    _ = r := mul_one _

omit [Fintype B] [DecidableEq B] in
/-- The expansion of `U` in the matrix units of Alice's system. -/
theorem exists_expansion_left (U : Matrix (A × B) (A × B) ℂ) :
    ∃ (P : Fin (Fintype.card (A × A)) → Matrix A A ℂ)
      (Q : Fin (Fintype.card (A × A)) → Matrix B B ℂ), U = ∑ j, P j ⊗ₖ Q j := by
  set e := (Fintype.equivFin (A × A)).symm
  refine ⟨fun j => Matrix.of fun x x' => if x = (e j).1 ∧ x' = (e j).2 then 1 else 0,
    fun j => Matrix.of fun y y' => U ((e j).1, y) ((e j).2, y'), ?_⟩
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply]
  symm
  refine (Equiv.sum_comp e (fun p : A × A =>
    (if x = p.1 ∧ x' = p.2 then (1 : ℂ) else 0) * U (p.1, y) (p.2, y'))).trans ?_
  simp [Fintype.sum_prod_type, ite_and]

omit [Fintype A] [DecidableEq A] in
/-- The expansion of `U` in the matrix units of Bob's system. -/
theorem exists_expansion_right (U : Matrix (A × B) (A × B) ℂ) :
    ∃ (P : Fin (Fintype.card (B × B)) → Matrix A A ℂ)
      (Q : Fin (Fintype.card (B × B)) → Matrix B B ℂ), U = ∑ j, P j ⊗ₖ Q j := by
  set e := (Fintype.equivFin (B × B)).symm
  refine ⟨fun j => Matrix.of fun x x' => U (x, (e j).1) (x', (e j).2),
    fun j => Matrix.of fun y y' => if y = (e j).1 ∧ y' = (e j).2 then 1 else 0, ?_⟩
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply]
  symm
  refine (Equiv.sum_comp e (fun p : B × B =>
    U (x, p.1) (x', p.2) * (if y = p.1 ∧ y' = p.2 then (1 : ℂ) else 0))).trans ?_
  simp [Fintype.sum_prod_type, ite_and]

omit [DecidableEq B] in
/-- `r(U) ≤ d_A²`. -/
theorem opSchmidtRank_le_left (U : Matrix (A × B) (A × B) ℂ) :
    opSchmidtRank U ≤ Fintype.card A * Fintype.card A := by
  obtain ⟨P, Q, h⟩ := exists_expansion_left U
  rw [← Fintype.card_prod]
  exact Nat.sInf_le ⟨P, Q, h⟩

omit [DecidableEq A] in
/-- `r(U) ≤ d_B²`. -/
theorem opSchmidtRank_le_right (U : Matrix (A × B) (A × B) ℂ) :
    opSchmidtRank U ≤ Fintype.card B * Fintype.card B := by
  obtain ⟨P, Q, h⟩ := exists_expansion_right U
  rw [← Fintype.card_prod]
  exact Nat.sInf_le ⟨P, Q, h⟩

/-- `r(U) ≤ min(d_A, d_B)²`. -/
theorem opSchmidtRank_le_min (U : Matrix (A × B) (A × B) ℂ) :
    opSchmidtRank U ≤
      min (Fintype.card A) (Fintype.card B) * min (Fintype.card A) (Fintype.card B) := by
  rcases le_total (Fintype.card A) (Fintype.card B) with h | h
  · rw [min_eq_left h]
    exact opSchmidtRank_le_left U
  · rw [min_eq_right h]
    exact opSchmidtRank_le_right U

/-- `κ₁(U)² ≤ r(U)` for unitary `U`. -/
theorem kappa1_sq_le_opSchmidtRank [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : kappa1 U ^ 2 ≤ opSchmidtRank U := by
  have hne : {r | ∃ (P : Fin r → Matrix A A ℂ) (Q : Fin r → Matrix B B ℂ),
      U = ∑ j, P j ⊗ₖ Q j}.Nonempty := ⟨_, exists_expansion_left U⟩
  obtain ⟨P, Q, h⟩ := Nat.sInf_mem hne
  exact kappa1_sq_le_of_eq_sum hU P Q h

/-- `1 ≤ κ₁(U) ≤ min(d_A, d_B)` for unitary `U`. -/
theorem kappa1_bounds [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) :
    1 ≤ kappa1 U ∧ kappa1 U ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) := by
  refine ⟨one_le_kappa1 hU, ?_⟩
  have h1 := kappa1_sq_le_opSchmidtRank hU
  have h2 : (opSchmidtRank U : ℝ) ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) *
      ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) := by
    exact_mod_cast opSchmidtRank_le_min U
  have h0 : (0 : ℝ) ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk := kappa1_nonneg U
  nlinarith

/-- Eq. (rankbound): `0 ≤ E(U) ≤ log r(U) ≤ 2 log min(d_A, d_B)`. -/
theorem rankBound_general [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) :
    0 ≤ assistedCapacity U ∧ assistedCapacity U ≤ Real.logb 2 (opSchmidtRank U) ∧
      Real.logb 2 (opSchmidtRank U) ≤
        2 * Real.logb 2 ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) := by
  have hk := one_le_kappa1 hU
  have hr := kappa1_sq_le_opSchmidtRank hU
  have hk2 : 0 < kappa1 U ^ 2 := by positivity
  have hr0 : (0 : ℝ) < opSchmidtRank U := hk2.trans_le hr
  set m := min (Fintype.card A) (Fintype.card B) with hm
  have hm2 : (opSchmidtRank U : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast opSchmidtRank_le_min U
  rw [assistedCapacity_eq hU]
  refine ⟨mul_nonneg two_pos.le (Real.logb_nonneg one_lt_two hk), ?_, ?_⟩
  · have e : 2 * Real.logb 2 (kappa1 U) = Real.logb 2 (kappa1 U ^ 2) := by
      rw [Real.logb_pow]
      norm_num
    rw [e]
    exact Real.logb_le_logb_of_le one_lt_two hk2 hr
  · have e : 2 * Real.logb 2 (m : ℝ) = Real.logb 2 ((m : ℝ) ^ 2) := by
      rw [Real.logb_pow]
      norm_num
    rw [e]
    exact Real.logb_le_logb_of_le one_lt_two hr0 hm2

/-! ### Composition -/

omit [DecidableEq A] [DecidableEq B] in
/-- `(U V) ⊗ 1 = (U ⊗ 1)(V ⊗ 1)` on coefficient matrices. -/
theorem gate_mul {E F : Type*} (U V : Matrix (A × B) (A × B) ℂ) (M : Matrix (A × E) (B × F) ℂ) :
    gate (U * V) M = gate U (gate V M) := by
  ext x y
  simp only [gate, of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Prod.mk.eta]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Product bounds multiply under composition. -/
theorem ProductBound.mul {U V : Matrix (A × B) (A × B) ℂ} {κ κ' : ℝ} (hU : ProductBound U κ)
    (hV : ProductBound V κ') (hκ : 0 ≤ κ) : ProductBound (U * V) (κ * κ') := by
  intro E F _ _ _ _ a b ha hb
  rw [gate_mul]
  exact (hU.traceNorm_gate_le _).trans (mul_le_mul_of_nonneg_left (hV E F a b ha hb) hκ)

/-- Submultiplicativity: `κ₁(U V) ≤ κ₁(U) κ₁(V)`. -/
theorem kappa1_mul_le [Nonempty A] [Nonempty B] (U V : Matrix (A × B) (A × B) ℂ) :
    kappa1 (U * V) ≤ kappa1 U * kappa1 V :=
  kappa1_le_of_productBound ((productBound_kappa1 U).mul (productBound_kappa1 V) (kappa1_nonneg U))

/-- Subadditivity: `E(U V) ≤ E(U) + E(V)` and `E_Sep(U V) ≤ E_Sep(U) + E_Sep(V)`. -/
theorem subadditivity_general [Nonempty A] [Nonempty B] {U V : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (hV : V ∈ unitaryGroup (A × B) ℂ) :
    assistedCapacity (U * V) ≤ assistedCapacity U + assistedCapacity V ∧
      capacity (U * V) ≤ capacity U + capacity V := by
  have hUV : U * V ∈ unitaryGroup (A × B) ℂ := mul_mem hU hV
  have h1 := one_le_kappa1 hUV
  have hU1 := one_le_kappa1 hU
  have hV1 := one_le_kappa1 hV
  have key : 2 * Real.logb 2 (kappa1 (U * V)) ≤
      2 * Real.logb 2 (kappa1 U) + 2 * Real.logb 2 (kappa1 V) := by
    rw [← mul_add, ← Real.logb_mul (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two (by positivity) (kappa1_mul_le U V)) two_pos.le
  rw [assistedCapacity_eq hUV, assistedCapacity_eq hU, assistedCapacity_eq hV, capacity_eq hUV,
    capacity_eq hU, capacity_eq hV]
  exact ⟨key, key⟩

/-! ### Parallel composition -/

section Tensor

variable {A₁ B₁ A₂ B₂ : Type} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
  [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] in
/-- The entries of `U ⊗ V`. -/
theorem tensorGate_apply (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (x₁ : A₁) (x₂ : A₂) (y₁ : B₁) (y₂ : B₂) (p₁ : A₁) (p₂ : A₂) (q₁ : B₁) (q₂ : B₂) :
    tensorGate U V ((x₁, x₂), (y₁, y₂)) ((p₁, p₂), (q₁, q₂)) =
      U (x₁, y₁) (p₁, q₁) * V (x₂, y₂) (p₂, q₂) :=
  rfl

/-- The relabelling `X₂ × (X₁ × E) ≃ (X₁ × X₂) × E`. -/
def swapAssoc (X₁ X₂ E : Type*) : X₂ × (X₁ × E) ≃ (X₁ × X₂) × E where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun q := (q.1.2, (q.1.1, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] in
theorem swapAssoc_apply {X₁ X₂ E : Type*} (x₂ : X₂) (x₁ : X₁) (e : E) :
    swapAssoc X₁ X₂ E (x₂, (x₁, e)) = ((x₁, x₂), e) :=
  rfl

omit [DecidableEq A₁] [DecidableEq B₁] in
/-- `U ⊗ 1` acts as `U` with the second local systems moved to the ancillas. -/
theorem gate_tensorGate_one_left {E F : Type} (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (M : Matrix ((A₁ × A₂) × E) ((B₁ × B₂) × F) ℂ) :
    (gate (tensorGate U (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)) M).submatrix
        (Equiv.prodAssoc A₁ A₂ E).symm (Equiv.prodAssoc B₁ B₂ F).symm =
      gate U (M.submatrix (Equiv.prodAssoc A₁ A₂ E).symm (Equiv.prodAssoc B₁ B₂ F).symm) := by
  ext ⟨x₁, x₂, e⟩ ⟨y₁, y₂, f⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, gate, of_apply, Fintype.sum_prod_type,
    tensorGate_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [DecidableEq A₂] [DecidableEq B₂] in
/-- `1 ⊗ V` acts as `V` with the first local systems moved to the ancillas. -/
theorem gate_tensorGate_one_right {E F : Type} (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (M : Matrix ((A₁ × A₂) × E) ((B₁ × B₂) × F) ℂ) :
    (gate (tensorGate (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) V) M).submatrix
        (swapAssoc A₁ A₂ E) (swapAssoc B₁ B₂ F) =
      gate V (M.submatrix (swapAssoc A₁ A₂ E) (swapAssoc B₁ B₂ F)) := by
  ext ⟨x₂, x₁, e⟩ ⟨y₂, y₁, f⟩
  simp only [submatrix_apply, swapAssoc_apply, gate, of_apply, Fintype.sum_prod_type,
    tensorGate_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `U ⊗ V = (U ⊗ 1)(1 ⊗ V)`. -/
theorem tensorGate_eq_mul (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorGate U V = tensorGate U (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) *
      tensorGate (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) V := by
  unfold tensorGate
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `κ₁(U)` is a product bound for `U ⊗ 1`. -/
theorem productBound_tensorGate_one_left [Nonempty A₁] [Nonempty B₁]
    (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) :
    ProductBound (tensorGate U (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)) (kappa1 U) := by
  intro E F _ _ _ _ a b ha hb
  rw [← traceNorm_submatrix_equiv _ (Equiv.prodAssoc A₁ A₂ E).symm (Equiv.prodAssoc B₁ B₂ F).symm,
    gate_tensorGate_one_left]
  refine productBound_kappa1 U (A₂ × E) (B₂ × F) (a ∘ (Equiv.prodAssoc A₁ A₂ E).symm)
    (b ∘ (Equiv.prodAssoc B₁ B₂ F).symm) ?_ ?_
  · rw [← ha]
    exact Equiv.sum_comp (Equiv.prodAssoc A₁ A₂ E).symm fun i => ‖a i‖ ^ 2
  · rw [← hb]
    exact Equiv.sum_comp (Equiv.prodAssoc B₁ B₂ F).symm fun j => ‖b j‖ ^ 2

/-- `κ₁(V)` is a product bound for `1 ⊗ V`. -/
theorem productBound_tensorGate_one_right [Nonempty A₂] [Nonempty B₂]
    (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    ProductBound (tensorGate (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) V) (kappa1 V) := by
  intro E F _ _ _ _ a b ha hb
  rw [← traceNorm_submatrix_equiv _ (swapAssoc A₁ A₂ E) (swapAssoc B₁ B₂ F),
    gate_tensorGate_one_right]
  refine productBound_kappa1 V (A₁ × E) (B₁ × F) (a ∘ swapAssoc A₁ A₂ E)
    (b ∘ swapAssoc B₁ B₂ F) ?_ ?_
  · rw [← ha]
    exact Equiv.sum_comp (swapAssoc A₁ A₂ E) fun i => ‖a i‖ ^ 2
  · rw [← hb]
    exact Equiv.sum_comp (swapAssoc B₁ B₂ F) fun j => ‖b j‖ ^ 2

omit [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂] in
/-- A product of product inputs is mapped by `U ⊗ V` to the Kronecker product of the outputs. -/
theorem gate_tensorGate_vecMulVec {E₁ E₂ F₁ F₂ : Type} (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) (a : A₁ × E₁ → ℂ) (b : B₁ × F₁ → ℂ) (c : A₂ × E₂ → ℂ)
    (d : B₂ × F₂ → ℂ) :
    gate (tensorGate U V) (vecMulVec (fun x : (A₁ × A₂) × (E₁ × E₂) => a (x.1.1, x.2.1) *
        c (x.1.2, x.2.2)) (fun y : (B₁ × B₂) × (F₁ × F₂) => b (y.1.1, y.2.1) * d (y.1.2, y.2.2))) =
      (gate U (vecMulVec a b) ⊗ₖ gate V (vecMulVec c d)).submatrix
        (Equiv.prodProdProdComm A₁ A₂ E₁ E₂) (Equiv.prodProdProdComm B₁ B₂ F₁ F₂) := by
  ext ⟨⟨x₁, x₂⟩, e₁, e₂⟩ ⟨⟨y₁, y₂⟩, f₁, f₂⟩
  simp only [submatrix_apply, Equiv.prodProdProdComm_apply, gate, of_apply, kroneckerMap_apply,
    vecMulVec_apply, Fintype.sum_prod_type, tensorGate_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]

/-- Multiplicativity: `κ₁(U ⊗ V) = κ₁(U) κ₁(V)` for all operators `U`, `V`. -/
theorem kappa1_tensorGate (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    kappa1 (tensorGate U V) = kappa1 U * kappa1 V := by
  refine le_antisymm ?_ ?_
  · refine kappa1_le_of_productBound ?_
    rw [tensorGate_eq_mul]
    exact (productBound_tensorGate_one_left U).mul (productBound_tensorGate_one_right V)
      (kappa1_nonneg U)
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
    obtain ⟨c, d, hc, hd, hcd⟩ := exists_kappa1_attained V
    have hac : ∑ x : (A₁ × A₂) × (A₁ × A₂), ‖a (x.1.1, x.2.1) * c (x.1.2, x.2.2)‖ ^ 2 = 1 := by
      have h := Equiv.sum_comp (Equiv.prodProdProdComm A₁ A₂ A₁ A₂)
        (fun y : (A₁ × A₁) × (A₂ × A₂) => ‖a y.1 * c y.2‖ ^ 2)
      beta_reduce at h
      rw [sum_norm_sq_prod, ha, hc, one_mul] at h
      exact h
    have hbd : ∑ y : (B₁ × B₂) × (B₁ × B₂), ‖b (y.1.1, y.2.1) * d (y.1.2, y.2.2)‖ ^ 2 = 1 := by
      have h := Equiv.sum_comp (Equiv.prodProdProdComm B₁ B₂ B₁ B₂)
        (fun y : (B₁ × B₁) × (B₂ × B₂) => ‖b y.1 * d y.2‖ ^ 2)
      beta_reduce at h
      rw [sum_norm_sq_prod, hb, hd, one_mul] at h
      exact h
    have h := productBound_kappa1 (tensorGate U V) (A₁ × A₂) (B₁ × B₂) _ _ hac hbd
    rw [gate_tensorGate_vecMulVec, traceNorm_submatrix_equiv, traceNorm_kronecker, hab,
      hcd] at h
    exact h

omit [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂] in
/-- `U ⊗ V` is unitary when `U` and `V` are. -/
theorem tensorGate_mem_unitaryGroup {U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hU : U ∈ unitaryGroup (A₁ × B₁) ℂ)
    (hV : V ∈ unitaryGroup (A₂ × B₂) ℂ) :
    tensorGate U V ∈ unitaryGroup ((A₁ × A₂) × (B₁ × B₂)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU hV ⊢
  unfold tensorGate
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    hU, hV, one_kronecker_one, submatrix_one_equiv]

/-- Eq. (add): `E(U ⊗ V) = E(U) + E(V)`, and the same for `E_Sep`. -/
theorem additivity_general {U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hU : U ∈ unitaryGroup (A₁ × B₁) ℂ)
    (hV : V ∈ unitaryGroup (A₂ × B₂) ℂ) :
    assistedCapacity (tensorGate U V) = assistedCapacity U + assistedCapacity V ∧
      capacity (tensorGate U V) = capacity U + capacity V := by
  have hUV := tensorGate_mem_unitaryGroup hU hV
  have hU1 := one_le_kappa1 hU
  have hV1 := one_le_kappa1 hV
  have key : 2 * Real.logb 2 (kappa1 (tensorGate U V)) =
      2 * Real.logb 2 (kappa1 U) + 2 * Real.logb 2 (kappa1 V) := by
    rw [kappa1_tensorGate, Real.logb_mul (by positivity) (by positivity), mul_add]
  rw [assistedCapacity_eq hUV, assistedCapacity_eq hU, assistedCapacity_eq hV, capacity_eq hUV,
    capacity_eq hU, capacity_eq hV]
  exact ⟨key, key⟩

end Tensor

end E36
