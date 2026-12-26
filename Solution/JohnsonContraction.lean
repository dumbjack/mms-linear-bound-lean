module

public import Solution.OutlierReduction

/-!
# Johnson Down–Up L² Contraction and 1-Layer Abel Closure for C = 200

This module proves:
1. Exact Johnson down–up L² contraction `‖D_{k→s} h‖² ≤ (s(m-k) / (k(m-s))) ‖h‖²` for
   mean-zero functions `h` on `U.powersetCard k`, via the elementary 1-step commutator identity
   between `D_r` and `U_r` and induction on `r` (no spectral theory or matrices needed).
2. Centered Expander Mixing Lemma for `D_{k→s}`.
3. Down–up stay probability `≥ 9/10` for `A(M) = {S ∈ U.powersetCard k | y(S) > M}` when
   `M^2 ≤ 3k` and `s = k / 10`.
4. Cantelli disjoint-failure bound `≤ 2/27` for `S ∈ G_good \ A(M)`.
5. 1-layer Abel closure (`mms_of_heavy_positive`), completing the heavy-positive case for all
   `k ≥ 2` and `200 * k ≤ n`.
-/

@[expose] public section

open Finset BigOperators

namespace MMSLinear

/-! ### Section 1: Johnson 1-step down/up operators and exact L² contraction -/

/-- Normalized inner product on `U.powersetCard r`:
`⟨f, g⟩_r = (1 / |U.powersetCard r|) ∑_{S ∈ U.powersetCard r} f S * g S`. -/
noncomputable def levelInner {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (f g : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard r, f S * g S) / ((U.powersetCard r).card : ℝ)

/-- Normalized L² squared norm on `U.powersetCard r`. -/
noncomputable def levelNormSq {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (f : Finset α → ℝ) : ℝ :=
  levelInner U r f f

/-- Normalized expectation on `U.powersetCard r`. -/
noncomputable def levelMean {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard r, f S) / ((U.powersetCard r).card : ℝ)

/-- Multi-step down operator `D_{k → s}` from `U.powersetCard k` to `U.powersetCard s`:
`(D_{k→s} f)(R) = (1 / (m - s).choose (k - s)) ∑_{S ∈ U.powersetCard k, R ⊆ S} f S`. -/
noncomputable def downOp {α : Type*} [DecidableEq α] (U : Finset α) (k s : ℕ)
    (f : Finset α → ℝ) (R : Finset α) : ℝ :=
  (∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S) /
    (((U.card - s).choose (k - s) : ℕ) : ℝ)

/-- 1-step down operator `D_r` from `U.powersetCard r` to `U.powersetCard (r - 1)`. -/
noncomputable def downOp1 {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (f : Finset α → ℝ) (R : Finset α) : ℝ :=
  (∑ x ∈ U \ R, f (insert x R)) / ((U.card - (r - 1) : ℕ) : ℝ)

/-- 1-step up operator `U_r` from `U.powersetCard r` to `U.powersetCard (r + 1)`. -/
noncomputable def upOp1 {α : Type*} [DecidableEq α] (_U : Finset α) (r : ℕ)
    (g : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ x ∈ S, g (S.erase x)) / ((r + 1 : ℕ) : ℝ)

lemma levelNormSq_nonneg {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (f : Finset α → ℝ) : 0 ≤ levelNormSq U r f := by
  unfold levelNormSq levelInner
  exact div_nonneg (Finset.sum_nonneg (fun S _ => mul_self_nonneg (f S))) (Nat.cast_nonneg _)

/-- Cauchy–Schwarz for `levelInner`: `(⟨f, g⟩_r)^2 ≤ ‖f‖_r^2 * ‖g‖_r^2`. -/
lemma levelInner_sq_le {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) (hrm : r ≤ U.card)
    (f g : Finset α → ℝ) :
    (levelInner U r f g) ^ 2 ≤ levelNormSq U r f * levelNormSq U r g := by
  unfold levelNormSq levelInner
  have hN : (0 : ℝ) < ((U.powersetCard r).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hrm)
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U.powersetCard r) f g
  simpa only [sq] using hcs

/-- Double-counting identity for 1-step incidence between `U.powersetCard r` and
`U.powersetCard (r + 1)`. -/
lemma sum_step_incidence {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (F : Finset α → Finset α → ℝ) :
    ∑ R ∈ U.powersetCard r, ∑ x ∈ U \ R, F R (insert x R) =
      ∑ S ∈ U.powersetCard (r + 1), ∑ x ∈ S, F (S.erase x) S := by
  classical
  have hL : ∑ R ∈ U.powersetCard r, ∑ x ∈ U \ R, F R (insert x R) =
      ∑ R ∈ U.powersetCard r, ∑ S ∈ U.powersetCard (r + 1),
        if R ⊆ S then F R S else 0 := by
    apply Finset.sum_congr rfl; intro R hR
    rw [Finset.mem_powersetCard] at hR
    have hbij : ∑ x ∈ U \ R, F R (insert x R) =
        ∑ S ∈ (U.powersetCard (r + 1)).filter (fun S => R ⊆ S), F R S := by
      refine Finset.sum_bij (fun x _ => insert x R) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.insert_subset hx.1 hR.1, by rw [Finset.card_insert_of_notMem hx.2, hR.2]⟩,
          Finset.subset_insert x R⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_sdiff] at hx₁ hx₂
        have hmem : x₁ ∈ insert x₂ R := heq ▸ Finset.mem_insert_self x₁ R
        rw [Finset.mem_insert] at hmem
        exact hmem.resolve_right hx₁.2
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hne : (S \ R).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hS.2, hS.1.2, hR.2]; omega
        obtain ⟨x, hx⟩ := hne
        rw [Finset.mem_sdiff] at hx
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hS.1.1 hx.1, hx.2⟩, ?_⟩
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hx.1 hS.2)
        rw [Finset.card_insert_of_notMem hx.2, hR.2, hS.1.2]
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
  have hR : ∑ S ∈ U.powersetCard (r + 1), ∑ x ∈ S, F (S.erase x) S =
      ∑ S ∈ U.powersetCard (r + 1), ∑ R ∈ U.powersetCard r,
        if R ⊆ S then F R S else 0 := by
    apply Finset.sum_congr rfl; intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hbij : ∑ x ∈ S, F (S.erase x) S =
        ∑ R ∈ (U.powersetCard r).filter (fun R => R ⊆ S), F R S := by
      refine Finset.sum_bij (fun x _ => S.erase x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨(Finset.erase_subset x S).trans hS.1, by rw [Finset.card_erase_of_mem hx, hS.2]; omega⟩,
          Finset.erase_subset x S⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        by_contra hne
        have hmem : x₁ ∈ S.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁⟩
        rw [← heq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      · intro R hR
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
        have hne : (S \ R).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hR.2, hS.2, hR.1.2]; omega
        obtain ⟨x, hx⟩ := hne
        rw [Finset.mem_sdiff] at hx
        refine ⟨x, hx.1, ?_⟩
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          have hyR : y ∈ R := by
            by_contra hy_not
            have : y ∈ S \ R := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, hy_not⟩
            have hcard1 : (S \ R).card = 1 := by
              rw [Finset.card_sdiff_of_subset hR.2, hS.2, hR.1.2]; omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            have hx_eq : x = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_sdiff.mpr hx)
            have hy_eq : y = z := Finset.mem_singleton.mp (hz ▸ this)
            exact (Finset.mem_erase.mp hy).1 (hy_eq.trans hx_eq.symm)
          exact hyR
        · rw [Finset.card_erase_of_mem hx.1, hS.2, hR.1.2]; omega
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
  rw [hL, hR, Finset.sum_comm]

/-- Adjointness of 1-step down and up operators:
`⟨D_{r+1} f, g⟩_r = ⟨f, U_r g⟩_{r+1}`. -/
lemma inner_downOp1_eq_inner_upOp1 {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (_hrm : r + 1 ≤ U.card) (f g : Finset α → ℝ) :
    levelInner U r (downOp1 U (r + 1) f) g = levelInner U (r + 1) f (upOp1 U r g) := by
  unfold levelInner downOp1 upOp1
  simp only [Nat.add_sub_cancel, Finset.card_powersetCard]
  have h1 : ∑ R ∈ U.powersetCard r,
      ((∑ x ∈ U \ R, f (insert x R)) / ((U.card - r : ℕ) : ℝ)) * g R =
      (∑ R ∈ U.powersetCard r, ∑ x ∈ U \ R, f (insert x R) * g R) / ((U.card - r : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro R _
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  have h2 : ∑ S ∈ U.powersetCard (r + 1),
      f S * ((∑ x ∈ S, g (S.erase x)) / ((r + 1 : ℕ) : ℝ)) =
      (∑ S ∈ U.powersetCard (r + 1), ∑ x ∈ S, f S * g (S.erase x)) / ((r + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro S _
    rw [mul_div_assoc', Finset.mul_sum]
  rw [h1, h2, div_div, div_div]
  have hsum : ∑ R ∈ U.powersetCard r, ∑ x ∈ U \ R, f (insert x R) * g R =
      ∑ S ∈ U.powersetCard (r + 1), ∑ x ∈ S, f S * g (S.erase x) := by
    have := sum_step_incidence U r (fun R S => f S * g R)
    exact this
  rw [hsum]
  congr 1
  have hch : (U.card - r) * U.card.choose r = (r + 1) * U.card.choose (r + 1) := by
    have h := Nat.choose_succ_right_eq U.card r
    linarith [mul_comm (U.card.choose r) (U.card - r), mul_comm (U.card.choose (r + 1)) (r + 1)]
  exact_mod_cast hch

/-- `D_{r+1}` preserves mean zero: `E_r[D_{r+1} f] = E_{r+1}[f]`. -/
lemma levelMean_downOp1 {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (hrm : r + 1 ≤ U.card) (f : Finset α → ℝ) :
    levelMean U r (downOp1 U (r + 1) f) = levelMean U (r + 1) f := by
  have h := inner_downOp1_eq_inner_upOp1 U r hrm f (fun _ => 1)
  have hL : levelInner U r (downOp1 U (r + 1) f) (fun _ => 1) =
      levelMean U r (downOp1 U (r + 1) f) := by
    unfold levelInner levelMean; simp
  have hR : levelInner U (r + 1) f (upOp1 U r (fun _ => 1)) = levelMean U (r + 1) f := by
    unfold levelInner levelMean upOp1
    congr 1
    apply Finset.sum_congr rfl; intro S hS
    have hcard : S.card = r + 1 := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
      div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)), mul_one]
  linarith

/-- Key 1-step commutator identity on `U.powersetCard r` (for `1 ≤ r` and `r + 1 ≤ U.card`):
`(r + 1) * (m - r) * ‖U_r g‖_{r+1}^2 = r * (m - r + 1) * ‖D_r g‖_{r-1}^2 + (m - 2r) * ‖g‖_r^2`. -/
lemma commutator_norm_sq {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (hr : 1 ≤ r) (hrm : r + 1 ≤ U.card) (g : Finset α → ℝ) :
    ((r + 1 : ℕ) : ℝ) * ((U.card - r : ℕ) : ℝ) * levelNormSq U (r + 1) (upOp1 U r g) =
      (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) * levelNormSq U (r - 1) (downOp1 U r g) +
        ((U.card : ℝ) - 2 * (r : ℝ)) * levelNormSq U r g := by
  have hD : levelNormSq U (r - 1) (downOp1 U r g) =
      levelInner U r g (upOp1 U (r - 1) (downOp1 U r g)) := by
    have hr1 : (r - 1) + 1 = r := by omega
    unfold levelNormSq
    have h := inner_downOp1_eq_inner_upOp1 U (r - 1) (by omega) g (downOp1 U r g)
    rw [hr1] at h
    exact h
  have hU : levelNormSq U (r + 1) (upOp1 U r g) =
      levelInner U r (downOp1 U (r + 1) (upOp1 U r g)) g := by
    unfold levelNormSq
    exact (inner_downOp1_eq_inner_upOp1 U r hrm (upOp1 U r g) g).symm
  -- Pointwise commutator on every S ∈ U.powersetCard r:
  have hpt : ∀ S ∈ U.powersetCard r,
      ((r + 1 : ℕ) : ℝ) * ((U.card - r : ℕ) : ℝ) * downOp1 U (r + 1) (upOp1 U r g) S =
      (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) * upOp1 U (r - 1) (downOp1 U r g) S +
        ((U.card : ℝ) - 2 * (r : ℝ)) * g S := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hr_pos : ((r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1_pos : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hmr_pos : ((U.card - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmr1_pos : ((U.card - (r - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLHS : ((r + 1 : ℕ) : ℝ) * ((U.card - r : ℕ) : ℝ) *
        downOp1 U (r + 1) (upOp1 U r g) S =
        ((U.card - r : ℕ) : ℝ) * g S +
          ∑ y ∈ U \ S, ∑ x ∈ S, g ((insert y S).erase x) := by
      unfold downOp1 upOp1
      simp only [Nat.add_sub_cancel]
      rw [← Finset.sum_div, div_div, mul_comm ((r + 1 : ℕ) : ℝ), mul_div_cancel₀ _ (mul_ne_zero hmr_pos hr1_pos)]
      have hsplit : ∀ y ∈ U \ S, ∑ x ∈ insert y S, g ((insert y S).erase x) =
          g S + ∑ x ∈ S, g ((insert y S).erase x) := by
        intro y hy
        have hnot : y ∉ S := (Finset.mem_sdiff.mp hy).2
        rw [Finset.sum_insert hnot, Finset.erase_insert hnot]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hS.1, hS.2]
    have hRHS : (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) *
        upOp1 U (r - 1) (downOp1 U r g) S =
        (r : ℝ) * g S + ∑ x ∈ S, ∑ y ∈ U \ S, g (insert y (S.erase x)) := by
      unfold upOp1 downOp1
      have hr1 : (r - 1) + 1 = r := by omega
      rw [hr1, ← Finset.sum_div, div_div, mul_comm (r : ℝ),
        mul_div_cancel₀ _ (mul_ne_zero hmr1_pos hr_pos)]
      have hsplit : ∀ x ∈ S, ∑ y ∈ U \ (S.erase x), g (insert y (S.erase x)) =
          g S + ∑ y ∈ U \ S, g (insert y (S.erase x)) := by
        intro x hx
        have hdecomp : U \ (S.erase x) = insert x (U \ S) := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hyU, hnot⟩
            by_cases hyx : y = x
            · left; exact hyx
            · right; exact ⟨hyU, fun hyS => hnot ⟨hyx, hyS⟩⟩
          · rintro (rfl | ⟨hyU, hyS⟩)
            · exact ⟨hS.1 hx, fun h => h.1 rfl⟩
            · exact ⟨hyU, fun h => hyS h.2⟩
        have hnot : x ∉ U \ S := fun h => (Finset.mem_sdiff.mp h).2 hx
        rw [hdecomp, Finset.sum_insert hnot, Finset.insert_erase hx]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS.2]
    have hswap : ∑ y ∈ U \ S, ∑ x ∈ S, g ((insert y S).erase x) =
        ∑ x ∈ S, ∑ y ∈ U \ S, g (insert y (S.erase x)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x hx
      apply Finset.sum_congr rfl; intro y hy
      have hne : y ≠ x := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
      rw [Finset.erase_insert_of_ne hne]
    have hcast : ((U.card - r : ℕ) : ℝ) = (U.card : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    rw [hLHS, hRHS, hswap, hcast]
    ring
  rw [hU, hD]
  unfold levelNormSq levelInner
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S hS
  have hp := hpt S hS
  linear_combination hp * g S

/-- 1-step up contraction on mean-zero functions:
`‖U_r g‖_{r+1}^2 ≤ (r(m - r - 1) / ((r + 1)(m - r))) ‖g‖_r^2` for `1 ≤ r`, `r + 1 ≤ m`. -/
theorem upOp1_contraction {α : Type*} [DecidableEq α] (U : Finset α) :
    ∀ r : ℕ, 1 ≤ r → r + 1 ≤ U.card →
      ∀ g : Finset α → ℝ, levelMean U r g = 0 →
        levelNormSq U (r + 1) (upOp1 U r g) ≤
          ((r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1) /
            (((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)))) * levelNormSq U r g := by
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r' ih =>
    intro _ hrm g hmean
    set r := r' + 1
    have hr : 1 ≤ r := by omega
    have hcomm := commutator_norm_sq U r hr hrm g
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hmr_pos : (0 : ℝ) < (U.card : ℝ) - (r : ℝ) := by
      have : (r : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hrm
      linarith
    have hcast_mr : ((U.card - r : ℕ) : ℝ) = (U.card : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    have hcast_mr1 : ((U.card - (r - 1) : ℕ) : ℝ) = (U.card : ℝ) - (r : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : r - 1 ≤ U.card), Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    have hcast_r1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    -- Bound ‖D_r g‖_{r-1}^2:
    have hD_le : (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) * levelNormSq U (r - 1) (downOp1 U r g) ≤
        ((r : ℝ) - 1) * ((U.card : ℝ) - (r : ℝ)) * levelNormSq U r g := by
      rcases r' with _ | r''
      · -- Base case r = 1: D_1 g (∅) = levelMean U 1 g = 0
        have hD0 : levelNormSq U 0 (downOp1 U 1 g) = 0 := by
          unfold levelNormSq levelInner downOp1
          simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.card_singleton,
            Nat.cast_one, div_one, Nat.sub_self, Nat.sub_zero, Finset.sdiff_empty]
          have hm1 : (∑ x ∈ U, g {x}) = 0 := by
            unfold levelMean at hmean
            have hcard1 : (U.powersetCard 1).card = U.card := by simp
            have hpos1 : ((U.powersetCard 1).card : ℝ) ≠ 0 := by
              rw [hcard1]; exact Nat.cast_ne_zero.mpr (by omega)
            have hsum1 : ∑ S ∈ U.powersetCard 1, g S = 0 := (div_eq_zero_iff.mp hmean).resolve_right hpos1
            have hbij : ∑ x ∈ U, g {x} = ∑ S ∈ U.powersetCard 1, g S := by
              refine Finset.sum_bij (fun x _ => {x}) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro x hx; rw [Finset.mem_powersetCard]; exact ⟨Finset.singleton_subset_iff.mpr hx, rfl⟩
              · intro x₁ _ x₂ _ h; exact Finset.singleton_injective h
              · intro S hS
                rw [Finset.mem_powersetCard] at hS
                obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS.2
                exact ⟨x, Finset.singleton_subset_iff.mp hS.1, rfl⟩
            rw [hbij, hsum1]
          have hzero : ∑ x ∈ U, g (insert x ∅) = 0 := by simpa using hm1
          rw [hzero, zero_div, mul_zero]
        simp only [r, Nat.add_sub_cancel, hD0, mul_zero]
        norm_num
      · -- Inductive step r = r'' + 2 ≥ 2: use adjointness + IH at r' = r'' + 1
        have hr'_ge : 1 ≤ r'' + 1 := by omega
        have hr'_le : (r'' + 1) + 1 ≤ U.card := by omega
        have hmean_D : levelMean U (r'' + 1) (downOp1 U r g) = 0 := by
          rw [levelMean_downOp1 U (r'' + 1) hr'_le g, hmean]
        have hU_D := ih hr'_ge hr'_le (downOp1 U r g) hmean_D
        have hadj : levelNormSq U (r'' + 1) (downOp1 U r g) =
            levelInner U r g (upOp1 U (r'' + 1) (downOp1 U r g)) := by
          unfold levelNormSq
          exact inner_downOp1_eq_inner_upOp1 U (r'' + 1) hr'_le g (downOp1 U r g)
        have hcs := levelInner_sq_le U r (by omega) g (upOp1 U (r'' + 1) (downOp1 U r g))
        rw [← hadj] at hcs
        set c : ℝ := ((r'' + 1 : ℕ) : ℝ) * ((U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ) - 1) /
            ((((r'' + 1 : ℕ) : ℝ) + 1) * ((U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ)))
        have hD_norm : levelNormSq U (r'' + 1) (downOp1 U r g) ≤ c * levelNormSq U r g := by
          have hnn_D : 0 ≤ levelNormSq U (r'' + 1) (downOp1 U r g) := levelNormSq_nonneg _ _ _
          have hnn_g : 0 ≤ levelNormSq U r g := levelNormSq_nonneg _ _ _
          by_cases hD0 : levelNormSq U (r'' + 1) (downOp1 U r g) = 0
          · rw [hD0]
            have hc_nn : 0 ≤ c := by
              simp only [c]
              have h1 : (0 : ℝ) ≤ (U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ) - 1 := by
                have : ((r'' + 1 : ℕ) : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hr'_le
                linarith
              have h2 : (0 : ℝ) < (U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ) := by
                have : ((r'' + 1 : ℕ) : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hr'_le
                linarith
              positivity
            exact mul_nonneg hc_nn hnn_g
          · have hD_pos : 0 < levelNormSq U (r'' + 1) (downOp1 U r g) :=
              lt_of_le_of_ne hnn_D (Ne.symm hD0)
            have hsq : (levelNormSq U (r'' + 1) (downOp1 U r g)) ^ 2 ≤
                levelNormSq U r g * (c * levelNormSq U (r'' + 1) (downOp1 U r g)) :=
              hcs.trans (mul_le_mul_of_nonneg_left hU_D hnn_g)
            nlinarith
        have hmul_c : (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) * c =
            ((r : ℝ) - 1) * ((U.card : ℝ) - (r : ℝ)) := by
          rw [hcast_mr1]
          simp only [c, r]
          have h1 : (((r'' + 1 : ℕ) : ℝ) + 1) = ((r'' + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
          have h2 : (U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ) = (U.card : ℝ) - ((r'' + 1 + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          have h3 : (U.card : ℝ) - ((r'' + 1 : ℕ) : ℝ) - 1 = (U.card : ℝ) - ((r'' + 1 + 1 : ℕ) : ℝ) := by
            push_cast; ring
          have hne1 : ((r'' + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hne2 : (U.card : ℝ) - ((r'' + 1 + 1 : ℕ) : ℝ) + 1 ≠ 0 := by linarith
          rw [h1, h3, h2]
          field_simp [hne1, hne2]
          push_cast; ring
        have hcoeff_nn : 0 ≤ (r : ℝ) * ((U.card - (r - 1) : ℕ) : ℝ) := by positivity
        have hstep := mul_le_mul_of_nonneg_left hD_norm hcoeff_nn
        rw [← mul_assoc, hmul_c] at hstep
        simpa only [r, Nat.add_sub_cancel] using hstep
    -- Substitute hD_le into commutator_norm_sq and divide by (r + 1)(m - r):
    rw [hcast_r1, hcast_mr] at hcomm
    have hsum_le : ((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)) * levelNormSq U (r + 1) (upOp1 U r g) ≤
        ((r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1)) * levelNormSq U r g := by
      have hid : ((r : ℝ) - 1) * ((U.card : ℝ) - (r : ℝ)) * levelNormSq U r g +
          ((U.card : ℝ) - 2 * (r : ℝ)) * levelNormSq U r g =
          ((r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1)) * levelNormSq U r g := by ring
      linarith
    have hden_pos : 0 < ((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)) := mul_pos hr1_pos hmr_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

/-- 1-step down contraction on mean-zero functions:
`‖D_{r+1} f‖_r^2 ≤ (r(m - r - 1) / ((r + 1)(m - r))) ‖f‖_{r+1}^2`. -/
theorem downOp1_contraction {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (hr : 1 ≤ r) (hrm : r + 1 ≤ U.card) (f : Finset α → ℝ) (hmean : levelMean U (r + 1) f = 0) :
    levelNormSq U r (downOp1 U (r + 1) f) ≤
      ((r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1) /
        (((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)))) * levelNormSq U (r + 1) f := by
  have hmean_D : levelMean U r (downOp1 U (r + 1) f) = 0 := by
    rw [levelMean_downOp1 U r hrm f, hmean]
  have hU_D := upOp1_contraction U r hr hrm (downOp1 U (r + 1) f) hmean_D
  have hadj : levelNormSq U r (downOp1 U (r + 1) f) =
      levelInner U (r + 1) f (upOp1 U r (downOp1 U (r + 1) f)) := by
    unfold levelNormSq
    exact inner_downOp1_eq_inner_upOp1 U r hrm f (downOp1 U (r + 1) f)
  have hcs := levelInner_sq_le U (r + 1) hrm f (upOp1 U r (downOp1 U (r + 1) f))
  rw [← hadj] at hcs
  set c : ℝ := (r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1) /
      (((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)))
  have hnn_D : 0 ≤ levelNormSq U r (downOp1 U (r + 1) f) := levelNormSq_nonneg _ _ _
  have hnn_f : 0 ≤ levelNormSq U (r + 1) f := levelNormSq_nonneg _ _ _
  by_cases hD0 : levelNormSq U r (downOp1 U (r + 1) f) = 0
  · rw [hD0]
    have hc_nn : 0 ≤ c := by
      simp only [c]
      have h1 : (0 : ℝ) ≤ (U.card : ℝ) - (r : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hrm
        linarith
      have h2 : (0 : ℝ) < (U.card : ℝ) - (r : ℝ) := by
        have : (r : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hrm
        linarith
      positivity
    exact mul_nonneg hc_nn hnn_f
  · have hD_pos : 0 < levelNormSq U r (downOp1 U (r + 1) f) :=
      lt_of_le_of_ne hnn_D (Ne.symm hD0)
    have hsq : (levelNormSq U r (downOp1 U (r + 1) f)) ^ 2 ≤
        levelNormSq U (r + 1) f * (c * levelNormSq U r (downOp1 U (r + 1) f)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hU_D hnn_f)
    nlinarith

/-- Factorization of the multi-step down operator: `D_{r+1 → s} = D_{r → s} ∘ D_{r+1}`. -/
lemma downOp_succ {α : Type*} [DecidableEq α] (U : Finset α) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r + 1 ≤ U.card) (f : Finset α → ℝ)
    (R : Finset α) (hR : R ∈ U.powersetCard s) :
    downOp U (r + 1) s f R = downOp U r s (downOp1 U (r + 1) f) R := by
  classical
  rw [Finset.mem_powersetCard] at hR
  unfold downOp downOp1
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_div, div_div]
  have hsum : ∑ T ∈ (U.powersetCard r).filter (fun T => R ⊆ T), ∑ x ∈ U \ T, f (insert x T) =
      ((r + 1 - s : ℕ) : ℝ) * ∑ S ∈ (U.powersetCard (r + 1)).filter (fun S => R ⊆ S), f S := by
    have hinc := sum_step_incidence U r (fun T S => if R ⊆ T then f S else 0)
    have hL : ∑ T ∈ U.powersetCard r, ∑ x ∈ U \ T, (if R ⊆ T then f (insert x T) else 0) =
        ∑ T ∈ (U.powersetCard r).filter (fun T => R ⊆ T), ∑ x ∈ U \ T, f (insert x T) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro T _
      split_ifs with hRT
      · rfl
      · simp
    have hR' : ∑ S ∈ U.powersetCard (r + 1), ∑ x ∈ S, (if R ⊆ S.erase x then f S else 0) =
        ((r + 1 - s : ℕ) : ℝ) * ∑ S ∈ (U.powersetCard (r + 1)).filter (fun S => R ⊆ S), f S := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro S hS
      rw [Finset.mem_powersetCard] at hS
      by_cases hRS : R ⊆ S
      · simp only [hRS, ite_true]
        have hcond : ∀ x ∈ S, (if R ⊆ S.erase x then f S else 0) =
            if x ∈ S \ R then f S else 0 := by
          intro x hx
          have hiff : R ⊆ S.erase x ↔ x ∈ S \ R := by
            rw [Finset.mem_sdiff]
            constructor
            · intro h; exact ⟨hx, fun hxR => (Finset.mem_erase.mp (h hxR)).1 rfl⟩
            · rintro ⟨_, hxR⟩ y hyR
              exact Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ hyR), hRS hyR⟩
          simp [hiff]
        rw [Finset.sum_congr rfl hcond, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        have hfilt : S.filter (fun x => x ∈ S \ R) = S \ R := by
          ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hfilt, Finset.card_sdiff_of_subset hRS, hS.2, hR.2]
      · simp only [hRS, ite_false]
        apply Finset.sum_eq_zero; intro x _
        have hnot : ¬ (R ⊆ S.erase x) := fun h => hRS (h.trans (Finset.erase_subset x S))
        simp [hnot]
    rw [← hL, hinc, hR']
  rw [hsum]
  have hch : (r + 1 - s) * (U.card - s).choose (r + 1 - s) =
      (U.card - r) * (U.card - s).choose (r - s) := by
    have h1 : r + 1 - s = (r - s) + 1 := by omega
    rw [h1]
    have h2 := Nat.choose_succ_right_eq (U.card - s) (r - s)
    have h3 : U.card - s - (r - s) = U.card - r := by omega
    rw [h3] at h2
    linarith [mul_comm ((U.card - s).choose (r - s + 1)) (r - s + 1),
      mul_comm ((U.card - s).choose (r - s)) (U.card - r)]
  have hch_r : ((r + 1 - s : ℕ) : ℝ) * (((U.card - s).choose (r + 1 - s) : ℕ) : ℝ) =
      ((U.card - r : ℕ) : ℝ) * (((U.card - s).choose (r - s) : ℕ) : ℝ) := by
    exact_mod_cast hch
  have hd1 : (((U.card - s).choose (r + 1 - s) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd2 : (((U.card - s).choose (r - s) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd3 : ((U.card - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hd1 (mul_ne_zero hd3 hd2)]
  calc (∑ S ∈ (U.powersetCard (r + 1)).filter (fun S => R ⊆ S), f S) *
        (((U.card - r : ℕ) : ℝ) * (((U.card - s).choose (r - s) : ℕ) : ℝ))
      = (∑ S ∈ (U.powersetCard (r + 1)).filter (fun S => R ⊆ S), f S) *
          (((r + 1 - s : ℕ) : ℝ) * (((U.card - s).choose (r + 1 - s) : ℕ) : ℝ)) := by rw [← hch_r]
    _ = _ := by ring

/-- Base case `downOp U s s f R = f R` for `R ∈ U.powersetCard s`. -/
lemma downOp_self {α : Type*} [DecidableEq α] (U : Finset α) (s : ℕ)
    (f : Finset α → ℝ) (R : Finset α) (hR : R ∈ U.powersetCard s) :
    downOp U s s f R = f R := by
  classical
  unfold downOp
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
  have hfilt : (U.powersetCard s).filter (fun S => R ⊆ S) = {R} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    rw [Finset.mem_powersetCard] at hR
    constructor
    · rintro ⟨⟨_, hScard⟩, hRS⟩
      exact (Finset.eq_of_subset_of_card_le hRS (by omega)).symm
    · rintro rfl; exact ⟨hR, Subset.refl _⟩
  rw [hfilt, Finset.sum_singleton]

/-- Multi-step down contraction on mean-zero functions:
`‖D_{k→s} f‖_s^2 ≤ (s(m - k) / (k(m - s))) ‖f‖_k^2` for `1 ≤ s ≤ k ≤ m`. -/
theorem downOp_contraction {α : Type*} [DecidableEq α] (U : Finset α) (s : ℕ) (hs : 1 ≤ s) :
    ∀ k : ℕ, s ≤ k → k ≤ U.card →
      ∀ f : Finset α → ℝ, levelMean U k f = 0 →
        levelNormSq U s (downOp U k s f) ≤
          ((s : ℝ) * ((U.card : ℝ) - (k : ℝ)) /
            ((k : ℝ) * ((U.card : ℝ) - (s : ℝ)))) * levelNormSq U k f := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ r ih =>
    intro hsr hrm f hmean
    by_cases heq : s = r + 1
    · rw [← heq] at hrm hmean ⊢
      have hnorm : levelNormSq U s (downOp U s s f) = levelNormSq U s f := by
        unfold levelNormSq levelInner
        congr 1
        apply Finset.sum_congr rfl; intro R hR
        rw [downOp_self U s f R hR]
      rw [hnorm]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hms_nn : (0 : ℝ) ≤ (U.card : ℝ) - (s : ℝ) := by
        have : (s : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hrm
        linarith
      by_cases hms0 : (U.card : ℝ) - (s : ℝ) = 0
      · -- s = U.card, so U.powersetCard s = {U}, and mean 0 implies f U = 0
        have hUs : U.card = s := by
          have : (U.card : ℝ) = (s : ℝ) := by linarith
          exact_mod_cast this
        have hf0 : levelNormSq U s f = 0 := by
          unfold levelNormSq levelInner
          unfold levelMean at hmean
          have hcard : (U.powersetCard s).card = 1 := by rw [Finset.card_powersetCard, hUs, Nat.choose_self]
          have hsum0 : ∑ S ∈ U.powersetCard s, f S = 0 := by
            rw [hcard, Nat.cast_one, div_one] at hmean; exact hmean
          obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp hcard
          rw [hS₀, Finset.sum_singleton] at hsum0 ⊢
          rw [hsum0, mul_zero, zero_div]
        rw [hf0, mul_zero]
      · have hms_pos : (0 : ℝ) < (U.card : ℝ) - (s : ℝ) := lt_of_le_of_ne hms_nn (Ne.symm hms0)
        rw [div_self (mul_ne_zero hs_pos.ne' hms_pos.ne'), one_mul]
    · have hsr' : s ≤ r := by omega
      have hrm' : r ≤ U.card := by omega
      have hr1 : 1 ≤ r := by omega
      have hmean_D : levelMean U r (downOp1 U (r + 1) f) = 0 := by
        rw [levelMean_downOp1 U r hrm f, hmean]
      have hnorm_eq : levelNormSq U s (downOp U (r + 1) s f) =
          levelNormSq U s (downOp U r s (downOp1 U (r + 1) f)) := by
        unfold levelNormSq levelInner
        congr 1
        apply Finset.sum_congr rfl; intro R hR
        rw [downOp_succ U r s hsr' hrm f R hR]
      rw [hnorm_eq]
      have h1 := ih hsr' hrm' (downOp1 U (r + 1) f) hmean_D
      have h2 := downOp1_contraction U r hr1 hrm f hmean
      have hc1_nn : 0 ≤ (s : ℝ) * ((U.card : ℝ) - (r : ℝ)) /
          ((r : ℝ) * ((U.card : ℝ) - (s : ℝ))) := by
        have h1' : (0 : ℝ) ≤ (U.card : ℝ) - (r : ℝ) := by
          have : (r : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hrm'
          linarith
        have h2' : (0 : ℝ) < (U.card : ℝ) - (s : ℝ) := by
          have : (s : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : s < U.card)
          linarith
        positivity
      have hcomb := h1.trans (mul_le_mul_of_nonneg_left h2 hc1_nn)
      have htele : ((s : ℝ) * ((U.card : ℝ) - (r : ℝ)) / ((r : ℝ) * ((U.card : ℝ) - (s : ℝ)))) *
          ((r : ℝ) * ((U.card : ℝ) - (r : ℝ) - 1) / (((r : ℝ) + 1) * ((U.card : ℝ) - (r : ℝ)))) =
          (s : ℝ) * ((U.card : ℝ) - ((r + 1 : ℕ) : ℝ)) /
            (((r + 1 : ℕ) : ℝ) * ((U.card : ℝ) - (s : ℝ))) := by
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        have hmr_ne : (U.card : ℝ) - (r : ℝ) ≠ 0 := by
          have : (r : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hrm
          linarith
        have hms_ne : (U.card : ℝ) - (s : ℝ) ≠ 0 := by
          have : (s : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : s < U.card)
          linarith
        push_cast
        field_simp [hr_ne, hr1_ne, hmr_ne, hms_ne]
        ring
      rw [← mul_assoc, htele] at hcomb
      exact hcomb

/-- `D_{k → s}` preserves expectation: `E_s[D_{k→s} f] = E_k[f]`. -/
lemma levelMean_downOp {α : Type*} [DecidableEq α] (U : Finset α) (k s : ℕ)
    (hsk : s ≤ k) (hkm : k ≤ U.card) (f : Finset α → ℝ) :
    levelMean U s (downOp U k s f) = levelMean U k f := by
  classical
  unfold levelMean downOp
  simp only [Finset.card_powersetCard]
  rw [← Finset.sum_div, div_div]
  have hsum : ∑ R ∈ U.powersetCard s, ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S =
      (k.choose s : ℝ) * ∑ S ∈ U.powersetCard k, f S := by
    calc ∑ R ∈ U.powersetCard s, ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S
        = ∑ R ∈ U.powersetCard s, ∑ S ∈ U.powersetCard k, if R ⊆ S then f S else 0 := by
          apply Finset.sum_congr rfl; intro R _; rw [Finset.sum_filter]
      _ = ∑ S ∈ U.powersetCard k, ∑ R ∈ U.powersetCard s, if R ⊆ S then f S else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ U.powersetCard k, (k.choose s : ℝ) * f S := by
          apply Finset.sum_congr rfl; intro S hS
          rw [Finset.mem_powersetCard] at hS
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
          have hfilt : (U.powersetCard s).filter (fun R => R ⊆ S) = S.powersetCard s := by
            ext R; simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨_, hc⟩, hRS⟩ => ⟨hRS, hc⟩, fun ⟨hRS, hc⟩ => ⟨⟨hRS.trans hS.1, hc⟩, hRS⟩⟩
          rw [hfilt, Finset.card_powersetCard, hS.2]
      _ = (k.choose s : ℝ) * ∑ S ∈ U.powersetCard k, f S := by rw [Finset.mul_sum]
  rw [hsum]
  have hch : k.choose s * U.card.choose k = (U.card - s).choose (k - s) * U.card.choose s := by
    have h := @Nat.choose_mul U.card k s hsk
    linarith [mul_comm (U.card.choose k) (k.choose s),
      mul_comm (U.card.choose s) ((U.card - s).choose (k - s))]
  have hch_r : (k.choose s : ℝ) * (U.card.choose k : ℝ) =
      (((U.card - s).choose (k - s) : ℕ) : ℝ) * (U.card.choose s : ℝ) := by
    exact_mod_cast hch
  have hd1 : (((U.card - s).choose (k - s) : ℕ) : ℝ) * (U.card.choose s : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hd2 : (U.card.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  rw [div_eq_div_iff hd1 hd2]
  calc ((k.choose s : ℝ) * ∑ S ∈ U.powersetCard k, f S) * (U.card.choose k : ℝ)
      = (∑ S ∈ U.powersetCard k, f S) * ((k.choose s : ℝ) * (U.card.choose k : ℝ)) := by ring
    _ = _ := by rw [hch_r]

/-- Centered Expander Mixing Lemma for the multi-step down operator `D_{k → s}` on indicators
`1_A` and `1_G` (`A, G ⊆ U.powersetCard k`):
`⟨D 1_A, D 1_G⟩_s ≤ p_A * p_G + (s / k) * √(p_A * p_G)`. -/
theorem centered_expander_mixing {α : Type*} [DecidableEq α] (U : Finset α) (k s : ℕ)
    (hs : 1 ≤ s) (hsk : s ≤ k) (hkm : k ≤ U.card)
    (A G : Finset (Finset α)) (hA : A ⊆ U.powersetCard k) (hG : G ⊆ U.powersetCard k) :
    let f : Finset α → ℝ := fun S => if S ∈ A then 1 else 0
    let g : Finset α → ℝ := fun S => if S ∈ G then 1 else 0
    let N : ℝ := ((U.powersetCard k).card : ℝ)
    let pA : ℝ := (A.card : ℝ) / N
    let pG : ℝ := (G.card : ℝ) / N
    levelInner U s (downOp U k s f) (downOp U k s g) ≤
      pA * pG + ((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG) := by
  classical
  intro f g N pA pG
  have hN_pos : 0 < N := by
    simp only [N, Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hNs_pos : (0 : ℝ) < ((U.powersetCard s).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hf_mean : levelMean U k f = pA := by
    unfold levelMean; simp only [f, N, pA]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    have : (U.powersetCard k).filter (fun S => S ∈ A) = A := by
      ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
    rw [this]
  have hg_mean : levelMean U k g = pG := by
    unfold levelMean; simp only [g, N, pG]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    have : (U.powersetCard k).filter (fun S => S ∈ G) = G := by
      ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩
    rw [this]
  set f0 : Finset α → ℝ := fun S => f S - pA
  set g0 : Finset α → ℝ := fun S => g S - pG
  have hf0_mean : levelMean U k f0 = 0 := by
    unfold levelMean at hf_mean ⊢
    simp only [f0, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ _ hN_pos.ne', hf_mean, sub_self]
  have hg0_mean : levelMean U k g0 = 0 := by
    unfold levelMean at hg_mean ⊢
    simp only [g0, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ _ hN_pos.ne', hg_mean, sub_self]
  have hD_const : ∀ (c : ℝ) (R : Finset α), R ∈ U.powersetCard s →
      downOp U k s (fun _ => c) R = c := by
    intro c R hR
    rw [Finset.mem_powersetCard] at hR
    unfold downOp
    rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_subset U R k hR.1 (by omega), hR.2]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have hDf_split : ∀ R ∈ U.powersetCard s, downOp U k s f R = pA + downOp U k s f0 R := by
    intro R hR
    unfold downOp
    simp only [f0, Finset.sum_sub_distrib, sub_div]
    have hc := hD_const pA R hR
    unfold downOp at hc
    linarith
  have hDg_split : ∀ R ∈ U.powersetCard s, downOp U k s g R = pG + downOp U k s g0 R := by
    intro R hR
    unfold downOp
    simp only [g0, Finset.sum_sub_distrib, sub_div]
    have hc := hD_const pG R hR
    unfold downOp at hc
    linarith
  have hDf0_mean : levelMean U s (downOp U k s f0) = 0 := by
    rw [levelMean_downOp U k s hsk hkm f0, hf0_mean]
  have hDg0_mean : levelMean U s (downOp U k s g0) = 0 := by
    rw [levelMean_downOp U k s hsk hkm g0, hg0_mean]
  have hinner_split : levelInner U s (downOp U k s f) (downOp U k s g) =
      pA * pG + levelInner U s (downOp U k s f0) (downOp U k s g0) := by
    unfold levelInner
    have h1 : ∑ R ∈ U.powersetCard s, downOp U k s f R * downOp U k s g R =
        ∑ R ∈ U.powersetCard s,
          (pA * pG + pA * downOp U k s g0 R + pG * downOp U k s f0 R +
            downOp U k s f0 R * downOp U k s g0 R) := by
      apply Finset.sum_congr rfl; intro R hR
      rw [hDf_split R hR, hDg_split R hR]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs_f0 : ∑ R ∈ U.powersetCard s, downOp U k s f0 R = 0 := by
      unfold levelMean at hDf0_mean
      exact (div_eq_zero_iff.mp hDf0_mean).resolve_right hNs_pos.ne'
    have hs_g0 : ∑ R ∈ U.powersetCard s, downOp U k s g0 R = 0 := by
      unfold levelMean at hDg0_mean
      exact (div_eq_zero_iff.mp hDg0_mean).resolve_right hNs_pos.ne'
    rw [hs_f0, hs_g0, mul_zero, mul_zero, add_zero, add_zero, add_div,
      mul_div_cancel_left₀ _ hNs_pos.ne']
  rw [hinner_split]
  -- Bound |⟨D f0, D g0⟩_s| ≤ √(‖D f0‖^2 * ‖D g0‖^2) ≤ (s/k) * √(pA * pG)
  have hlam_le : (s : ℝ) * ((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) * ((U.card : ℝ) - (s : ℝ))) ≤
      (s : ℝ) / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hms_nn : (0 : ℝ) ≤ (U.card : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : s ≤ U.card)
      linarith
    by_cases hms0 : (U.card : ℝ) - (s : ℝ) = 0
    · rw [hms0, mul_zero, div_zero]; positivity
    · have hms_pos : (0 : ℝ) < (U.card : ℝ) - (s : ℝ) := lt_of_le_of_ne hms_nn (Ne.symm hms0)
      rw [div_le_div_iff₀ (mul_pos hk_pos hms_pos) hk_pos]
      have hsk_r : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
      have hsk_nn : 0 ≤ (s : ℝ) * (k : ℝ) := by positivity
      nlinarith
  have hf0_norm : levelNormSq U k f0 ≤ pA := by
    unfold levelNormSq levelInner
    have hexp : ∑ S ∈ U.powersetCard k, f0 S * f0 S =
        (∑ S ∈ U.powersetCard k, f S) - 2 * pA * (∑ S ∈ U.powersetCard k, f S) + N * pA ^ 2 := by
      have h1 : ∀ S ∈ U.powersetCard k, f0 S * f0 S = f S - 2 * pA * f S + pA ^ 2 := by
        intro S _; simp only [f0, f]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsf : ∑ S ∈ U.powersetCard k, f S = N * pA := by
      unfold levelMean at hf_mean; rw [← hf_mean]; exact (mul_div_cancel₀ _ hN_pos.ne').symm
    rw [hexp, hsf]
    have hval : (N * pA - 2 * pA * (N * pA) + N * pA ^ 2) / N = pA - pA ^ 2 := by
      field_simp [hN_pos.ne']; ring
    rw [hval]; nlinarith [sq_nonneg pA]
  have hg0_norm : levelNormSq U k g0 ≤ pG := by
    unfold levelNormSq levelInner
    have hexp : ∑ S ∈ U.powersetCard k, g0 S * g0 S =
        (∑ S ∈ U.powersetCard k, g S) - 2 * pG * (∑ S ∈ U.powersetCard k, g S) + N * pG ^ 2 := by
      have h1 : ∀ S ∈ U.powersetCard k, g0 S * g0 S = g S - 2 * pG * g S + pG ^ 2 := by
        intro S _; simp only [g0, g]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsg : ∑ S ∈ U.powersetCard k, g S = N * pG := by
      unfold levelMean at hg_mean; rw [← hg_mean]; exact (mul_div_cancel₀ _ hN_pos.ne').symm
    rw [hexp, hsg]
    have hval : (N * pG - 2 * pG * (N * pG) + N * pG ^ 2) / N = pG - pG ^ 2 := by
      field_simp [hN_pos.ne']; ring
    rw [hval]; nlinarith [sq_nonneg pG]
  have hc_f : levelNormSq U s (downOp U k s f0) ≤ ((s : ℝ) / (k : ℝ)) * pA := by
    calc levelNormSq U s (downOp U k s f0)
        ≤ ((s : ℝ) * ((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) * ((U.card : ℝ) - (s : ℝ)))) *
            levelNormSq U k f0 := downOp_contraction U s hs k hsk hkm f0 hf0_mean
      _ ≤ ((s : ℝ) / (k : ℝ)) * levelNormSq U k f0 :=
            mul_le_mul_of_nonneg_right hlam_le (levelNormSq_nonneg _ _ _)
      _ ≤ ((s : ℝ) / (k : ℝ)) * pA := mul_le_mul_of_nonneg_left hf0_norm (by positivity)
  have hc_g : levelNormSq U s (downOp U k s g0) ≤ ((s : ℝ) / (k : ℝ)) * pG := by
    calc levelNormSq U s (downOp U k s g0)
        ≤ ((s : ℝ) * ((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) * ((U.card : ℝ) - (s : ℝ)))) *
            levelNormSq U k g0 := downOp_contraction U s hs k hsk hkm g0 hg0_mean
      _ ≤ ((s : ℝ) / (k : ℝ)) * levelNormSq U k g0 :=
            mul_le_mul_of_nonneg_right hlam_le (levelNormSq_nonneg _ _ _)
      _ ≤ ((s : ℝ) / (k : ℝ)) * pG := mul_le_mul_of_nonneg_left hg0_norm (by positivity)
  have hcs := levelInner_sq_le U s (by omega) (downOp U k s f0) (downOp U k s g0)
  have hprod : levelNormSq U s (downOp U k s f0) * levelNormSq U s (downOp U k s g0) ≤
      (((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG)) ^ 2 := by
    have hpA_nn : 0 ≤ pA := by positivity
    have hpG_nn : 0 ≤ pG := by positivity
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hpA_nn hpG_nn)]
    have hmul := mul_le_mul hc_f hc_g (levelNormSq_nonneg _ _ _) (by positivity)
    linarith [show ((s : ℝ) / (k : ℝ)) * pA * (((s : ℝ) / (k : ℝ)) * pG) =
      ((s : ℝ) / (k : ℝ)) ^ 2 * (pA * pG) by ring]
  have hle_sqrt : levelInner U s (downOp U k s f0) (downOp U k s g0) ≤
      ((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG) := by
    have hsq : (levelInner U s (downOp U k s f0) (downOp U k s g0)) ^ 2 ≤
        (((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG)) ^ 2 := hcs.trans hprod
    have hrhs_nn : 0 ≤ ((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG) := by positivity
    nlinarith [sq_abs (levelInner U s (downOp U k s f0) (downOp U k s g0)),
      le_abs_self (levelInner U s (downOp U k s f0) (downOp U k s g0))]
  linarith

/-! ### Section 2: Down–Up Stay Probability for `A(M)` -/

/-- When `M = (1/2) * (n - k - 1) / (k - 1) - 1`, `M^2 ≤ 3k`, `s = k / 10`, and
`A = {S ∈ U.powersetCard k | M < y(S)}`, `G = {S ∈ U.powersetCard k | 0 ≤ y(S)}`,
the down–up stay probability satisfies `⟨D 1_A, D 1_G⟩_s ≥ (9/10) * p_A`. -/
theorem down_up_stay_prob {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hU : 200 * k - 1 ≤ U.card) (y : α → ℝ)
    (hy_sum : ∑ i ∈ U, y i = -1) (hy_sq : ∑ i ∈ U, (y i) ^ 2 ≤ 3)
    (M : ℝ) (hM : (197 / 2 : ℝ) ≤ M) (hM_sq : M ^ 2 ≤ 3 * (k : ℝ)) :
    let s : ℕ := k / 10
    letI := Classical.decPred (fun S : Finset α => M < ∑ i ∈ S, y i)
    letI := Classical.decPred (fun S : Finset α => 0 ≤ ∑ i ∈ S, y i)
    let A := (U.powersetCard k).filter (fun S => M < ∑ i ∈ S, y i)
    let G := (U.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)
    let f : Finset α → ℝ := fun S => if S ∈ A then 1 else 0
    let g : Finset α → ℝ := fun S => if S ∈ G then 1 else 0
    1 ≤ s ∧ s ≤ k ∧
    (9 / 10 : ℝ) * ((A.card : ℝ) / ((U.powersetCard k).card : ℝ)) ≤
      levelInner U s (downOp U k s f) (downOp U k s g) := by
  classical
  intro s A G f g
  have hk_big : 3234 ≤ k := by
    have hk_r : (3 * (k : ℝ)) ≥ (197 / 2 : ℝ) ^ 2 := by nlinarith
    have : (3234 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hs_ge : 1 ≤ s := by omega
  have hs_le : s ≤ k := by omega
  refine ⟨hs_ge, hs_le, ?_⟩
  have hkm : k ≤ U.card := by omega
  have hsm : s ≤ U.card := by omega
  have hs_lo : (9 / 100 : ℝ) * (k : ℝ) ≤ (s : ℝ) := by
    have h1 : 10 * s + 9 ≥ k := by omega
    have h1r : (10 : ℝ) * (s : ℝ) + 9 ≥ (k : ℝ) := by exact_mod_cast h1
    have hkr : (3234 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
    linarith
  have hs_hi : (s : ℝ) ≤ (1 / 10 : ℝ) * (k : ℝ) := by
    have h1 : 10 * s ≤ k := by omega
    have h1r : (10 : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  -- Step A: For every R ∈ U.powersetCard s with ∑_{i ∈ R} y i ≥ 4, downOp U k s g R ≥ 49 / 50
  have hup : ∀ R ∈ U.powersetCard s, (4 : ℝ) ≤ ∑ i ∈ R, y i →
      (49 / 50 : ℝ) ≤ downOp U k s g R := by
    intro R hR hyR
    rw [Finset.mem_powersetCard] at hR
    set W := U \ R
    have hW_card : W.card = U.card - s := by rw [Finset.card_sdiff_of_subset hR.1, hR.2]
    have hW2 : 2 ≤ W.card := by omega
    have hW1 : 1 ≤ W.card := by omega
    have hks_le : k - s ≤ W.card := by omega
    set ΩW := W.powersetCard (k - s)
    have hΩW_card : ΩW.card = (U.card - s).choose (k - s) := by
      rw [Finset.card_powersetCard, hW_card]
    have hΩW_ne : ΩW.Nonempty :=
      Finset.card_pos.mp (by rw [hΩW_card]; exact Nat.choose_pos (by omega))
    -- Bijection between {S ∈ U.powersetCard k | R ⊆ S} and W.powersetCard (k - s):
    have hsum_bij : ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), g S =
        ((ΩW.filter (fun Q => 0 ≤ (∑ i ∈ R, y i) + ∑ i ∈ Q, y i)).card : ℝ) := by
      have h1 : ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), g S =
          ∑ Q ∈ ΩW, if 0 ≤ (∑ i ∈ R, y i) + ∑ i ∈ Q, y i then (1 : ℝ) else 0 := by
        refine Finset.sum_bij (fun S _ => S \ R) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff hS.1.1 (Subset.refl _),
            by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hR.2]⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
        · intro Q hQ
          rw [Finset.mem_powersetCard] at hQ
          have hdisj : Disjoint Q R :=
            Finset.disjoint_left.mpr (fun a haQ haR => (Finset.mem_sdiff.mp (hQ.1 haQ)).2 haR)
          refine ⟨Q ∪ R, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.union_subset (hQ.1.trans Finset.sdiff_subset) hR.1,
            by rw [Finset.card_union_of_disjoint hdisj, hQ.2, hR.2]; omega⟩, Finset.subset_union_right⟩
        · intro S hS
          rw [Finset.mem_filter] at hS
          have hdisj : Disjoint (S \ R) R := Finset.sdiff_disjoint
          have hun : (S \ R) ∪ R = S := Finset.sdiff_union_of_subset hS.2
          have hys : ∑ i ∈ S, y i = (∑ i ∈ R, y i) + ∑ i ∈ S \ R, y i := by
            calc ∑ i ∈ S, y i = ∑ i ∈ (S \ R) ∪ R, y i := by rw [hun]
              _ = (∑ i ∈ S \ R, y i) + ∑ i ∈ R, y i := Finset.sum_union hdisj
              _ = (∑ i ∈ R, y i) + ∑ i ∈ S \ R, y i := add_comm _ _
          simp only [g, G, Finset.mem_filter, hS.1, true_and, hys]
      rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_const_zero, add_zero]
    unfold downOp
    rw [hsum_bij, ← hΩW_card]
    -- Apply cantelli_nonneg to Z(Q) = y(R) + y(Q) on ΩW:
    set cR : ℝ := ∑ i ∈ R, y i
    set Z : Finset α → ℝ := fun Q => cR + ∑ i ∈ Q, y i
    have hsumW : ∑ i ∈ W, y i = -1 - cR := by
      have hdisj : Disjoint W R := Finset.sdiff_disjoint
      have hun : W ∪ R = U := Finset.sdiff_union_of_subset hR.1
      have h := Finset.sum_union hdisj (f := y)
      rw [hun, hy_sum] at h
      linarith
    have hsqW : ∑ i ∈ W, (y i) ^ 2 ≤ 3 := by
      calc ∑ i ∈ W, (y i) ^ 2 ≤ ∑ i ∈ U, (y i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
        _ ≤ 3 := hy_sq
    set NW : ℝ := (ΩW.card : ℝ)
    have hNW_pos : 0 < NW := Nat.cast_pos.mpr hΩW_ne.card_pos
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by positivity
    have hW1_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
      linarith
    have hμ_eq : (∑ Q ∈ ΩW, Z Q) / NW = cR + (((k - s : ℕ) : ℝ) / (W.card : ℝ)) * (-1 - cR) := by
      simp only [Z, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
      rw [show (ΩW.card : ℝ) * cR / NW = cR from mul_div_cancel_left₀ cR hNW_pos.ne']
      congr 1
      have hm1 := subsetSum_moment_1 W (k - s) hW1 hks_le y
      rw [hsumW] at hm1
      simpa only [NW, ΩW, Finset.card_powersetCard] using hm1
    have hW_big : (199 : ℝ) * (k : ℝ) ≤ (W.card : ℝ) := by
      have h1 : 199 * k ≤ W.card := by omega
      exact_mod_cast h1
    have hks_r : ((k - s : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : k - s ≤ k := by omega
      exact_mod_cast this
    have hfrac_le : ((k - s : ℕ) : ℝ) / (W.card : ℝ) ≤ (1 / 199 : ℝ) := by
      rw [div_le_div_iff₀ hW_pos (by norm_num)]
      linarith
    have hfrac_nn : 0 ≤ ((k - s : ℕ) : ℝ) / (W.card : ℝ) := by positivity
    have hμ_ge : (3 : ℝ) ≤ (∑ Q ∈ ΩW, Z Q) / NW := by
      rw [hμ_eq]
      have hrew : cR + (((k - s : ℕ) : ℝ) / (W.card : ℝ)) * (-1 - cR) =
          cR * (1 - ((k - s : ℕ) : ℝ) / (W.card : ℝ)) - ((k - s : ℕ) : ℝ) / (W.card : ℝ) := by ring
      rw [hrew]
      nlinarith
    have hμ_pos : 0 < (∑ Q ∈ ΩW, Z Q) / NW := by linarith
    have hv_le : (∑ Q ∈ ΩW, (Z Q - (∑ Q' ∈ ΩW, Z Q') / NW) ^ 2) / NW ≤ (1 / 50 : ℝ) := by
      have hshift : ∀ Q ∈ ΩW, Z Q - (∑ Q' ∈ ΩW, Z Q') / NW =
          (∑ i ∈ Q, y i) - (∑ Q' ∈ ΩW, ∑ i ∈ Q', y i) / NW := by
        intro Q _
        simp only [Z, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
        rw [show (ΩW.card : ℝ) * cR / NW = cR from mul_div_cancel_left₀ cR hNW_pos.ne']
        ring
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [hshift Q hQ])]
      have hvar := subsetSum_variance_le W (k - s) hW2 hks_le y
      have hvar' : (∑ Q ∈ ΩW, ((∑ i ∈ Q, y i) - (∑ Q' ∈ ΩW, ∑ i ∈ Q', y i) / NW) ^ 2) / NW ≤
          (((k - s : ℕ) : ℝ) * ((W.card : ℝ) - ((k - s : ℕ) : ℝ)) /
            ((W.card : ℝ) * ((W.card : ℝ) - 1))) * (∑ i ∈ W, (y i) ^ 2) := hvar
      have hfac : ((k - s : ℕ) : ℝ) * ((W.card : ℝ) - ((k - s : ℕ) : ℝ)) /
          ((W.card : ℝ) * ((W.card : ℝ) - 1)) ≤ ((k - s : ℕ) : ℝ) / (W.card : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hW_pos hW1_pos) hW_pos]
        have hks1 : (1 : ℝ) ≤ ((k - s : ℕ) : ℝ) := by
          have : 1 ≤ k - s := by omega
          exact_mod_cast this
        have hkw : 0 ≤ ((k - s : ℕ) : ℝ) * (W.card : ℝ) := by positivity
        nlinarith
      have hsq_nn : 0 ≤ ∑ i ∈ W, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc _ ≤ (((k - s : ℕ) : ℝ) / (W.card : ℝ)) * (∑ i ∈ W, (y i) ^ 2) :=
            hvar'.trans (mul_le_mul_of_nonneg_right hfac hsq_nn)
        _ ≤ (1 / 199 : ℝ) * 3 := mul_le_mul hfrac_le hsqW hsq_nn (by norm_num)
        _ ≤ (1 / 50 : ℝ) := by norm_num
    have hcant := cantelli_nonneg ΩW hΩW_ne Z hμ_pos
    set μ := (∑ Q ∈ ΩW, Z Q) / NW
    set v := (∑ Q ∈ ΩW, (Z Q - μ) ^ 2) / NW
    have hv_nn : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNW_pos.le
    have hratio : (49 / 50 : ℝ) ≤ μ ^ 2 / (μ ^ 2 + v) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact hratio.trans hcant
  -- Step B: For every S ∈ A, at least 49/50 of R ∈ S.powersetCard s satisfy ∑_{i ∈ R} y i ≥ 4
  have hdown : ∀ S ∈ A,
      (49 / 50 : ℝ) ≤ (((S.powersetCard s).filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i)).card : ℝ) /
        (k.choose s : ℝ) := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hS2 : 2 ≤ S.card := by omega
    have hS1 : 1 ≤ S.card := by omega
    have hsS : s ≤ S.card := by omega
    set ΩS := S.powersetCard s
    have hΩS_card : ΩS.card = k.choose s := by rw [Finset.card_powersetCard, hS.1.2]
    have hΩS_ne : ΩS.Nonempty :=
      Finset.card_pos.mp (by rw [hΩS_card]; exact Nat.choose_pos hs_le)
    set NS : ℝ := (ΩS.card : ℝ)
    have hNS_pos : 0 < NS := Nat.cast_pos.mpr hΩS_ne.card_pos
    have hμS_eq : (∑ R ∈ ΩS, ∑ i ∈ R, y i) / NS = ((s : ℝ) / (k : ℝ)) * (∑ i ∈ S, y i) := by
      have hm1 := subsetSum_moment_1 S s hS1 hsS y
      simpa only [NS, ΩS, Finset.card_powersetCard, hS.1.2] using hm1
    have hμS_ge : (8 : ℝ) ≤ (∑ R ∈ ΩS, ∑ i ∈ R, y i) / NS := by
      rw [hμS_eq]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hsk_lo : (9 / 100 : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith
      nlinarith [hS.2]
    have hvS_le : (∑ R ∈ ΩS, ((∑ i ∈ R, y i) - (∑ R' ∈ ΩS, ∑ i ∈ R', y i) / NS) ^ 2) / NS ≤
        (3 / 10 : ℝ) := by
      have hvar := subsetSum_variance_le S s hS2 hsS y
      have hsqS : ∑ i ∈ S, (y i) ^ 2 ≤ 3 := by
        calc ∑ i ∈ S, (y i) ^ 2 ≤ ∑ i ∈ U, (y i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hS.1.1 (fun _ _ _ => sq_nonneg _)
          _ ≤ 3 := hy_sq
      have hfac : (s : ℝ) * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (s : ℝ) / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [div_le_div_iff₀ (mul_pos hk_pos hk1_pos) hk_pos]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        have hsk_nn : 0 ≤ (s : ℝ) * (k : ℝ) := by positivity
        nlinarith
      have hsk_hi : (s : ℝ) / (k : ℝ) ≤ (1 / 10 : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]; linarith
      have hsq_nn : 0 ≤ ∑ i ∈ S, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hvar' : (∑ R ∈ ΩS, ((∑ i ∈ R, y i) - (∑ R' ∈ ΩS, ∑ i ∈ R', y i) / NS) ^ 2) / NS ≤
          ((s : ℝ) * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1))) * (∑ i ∈ S, (y i) ^ 2) := by
        simpa only [NS, ΩS, hS.1.2] using hvar
      calc _ ≤ ((s : ℝ) / (k : ℝ)) * (∑ i ∈ S, (y i) ^ 2) :=
            hvar'.trans (mul_le_mul_of_nonneg_right hfac hsq_nn)
        _ ≤ (1 / 10 : ℝ) * 3 := mul_le_mul hsk_hi hsqS hsq_nn (by norm_num)
        _ = 3 / 10 := by ring
    set μS := (∑ R ∈ ΩS, ∑ i ∈ R, y i) / NS
    set vS := (∑ R ∈ ΩS, ((∑ i ∈ R, y i) - μS) ^ 2) / NS
    have hcant := cantelli_neg_bound ΩS hΩS_ne (fun R => ∑ i ∈ R, y i) 4 (by norm_num)
    have hsub : (ΩS.filter (fun R => ¬ ((4 : ℝ) ≤ ∑ i ∈ R, y i))).card ≤
        (ΩS.filter (fun R => (∑ i ∈ R, y i) - μS ≤ -4)).card := by
      apply Finset.card_le_card; intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨hR.1, by linarith⟩
    have hfail : ((ΩS.filter (fun R => ¬ ((4 : ℝ) ≤ ∑ i ∈ R, y i))).card : ℝ) / NS ≤
        (1 / 50 : ℝ) := by
      have hvS_nn : 0 ≤ vS := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNS_pos.le
      calc ((ΩS.filter (fun R => ¬ ((4 : ℝ) ≤ ∑ i ∈ R, y i))).card : ℝ) / NS
          ≤ ((ΩS.filter (fun R => (∑ i ∈ R, y i) - μS ≤ -4)).card : ℝ) / NS :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hNS_pos.le
        _ ≤ vS / (vS + 4 ^ 2) := hcant
        _ ≤ 1 / 50 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpart : (ΩS.filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i)).card +
        (ΩS.filter (fun R => ¬ ((4 : ℝ) ≤ ∑ i ∈ R, y i))).card = ΩS.card :=
      Finset.card_filter_add_card_filter_not _
    have hsum1 : ((ΩS.filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i)).card : ℝ) / NS +
        ((ΩS.filter (fun R => ¬ ((4 : ℝ) ≤ ∑ i ∈ R, y i))).card : ℝ) / NS = 1 := by
      rw [← add_div, ← Nat.cast_add, hpart, div_self hNS_pos.ne']
    rw [show (k.choose s : ℝ) = NS by simp only [NS, hΩS_card]]
    linarith
  -- Step C: Combine Step A and Step B via double counting on ⟨D f, D g⟩_s
  have hinner_eq : levelInner U s (downOp U k s f) (downOp U k s g) =
      (∑ S ∈ A, (∑ R ∈ S.powersetCard s, downOp U k s g R) / (k.choose s : ℝ)) /
        ((U.powersetCard k).card : ℝ) := by
    unfold levelInner
    simp only [Finset.card_powersetCard]
    have hL : ∑ R ∈ U.powersetCard s, downOp U k s f R * downOp U k s g R =
        (∑ S ∈ A, ∑ R ∈ S.powersetCard s, downOp U k s g R) /
          (((U.card - s).choose (k - s) : ℕ) : ℝ) := by
      unfold downOp
      calc ∑ R ∈ U.powersetCard s,
            ((∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S) /
              (((U.card - s).choose (k - s) : ℕ) : ℝ)) * downOp U k s g R
          = (∑ R ∈ U.powersetCard s,
              ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S * downOp U k s g R) /
              (((U.card - s).choose (k - s) : ℕ) : ℝ) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro R _
            rw [div_mul_eq_mul_div, Finset.sum_mul]
        _ = (∑ S ∈ A, ∑ R ∈ S.powersetCard s, downOp U k s g R) /
              (((U.card - s).choose (k - s) : ℕ) : ℝ) := by
            congr 1
            calc ∑ R ∈ U.powersetCard s,
                  ∑ S ∈ (U.powersetCard k).filter (fun S => R ⊆ S), f S * downOp U k s g R
                = ∑ R ∈ U.powersetCard s, ∑ S ∈ U.powersetCard k,
                    if R ⊆ S then f S * downOp U k s g R else 0 := by
                  apply Finset.sum_congr rfl; intro R _; rw [Finset.sum_filter]
              _ = ∑ S ∈ U.powersetCard k, ∑ R ∈ U.powersetCard s,
                    if R ⊆ S then f S * downOp U k s g R else 0 := Finset.sum_comm
              _ = ∑ S ∈ A, ∑ R ∈ S.powersetCard s, downOp U k s g R := by
                  have hsubA : A ⊆ U.powersetCard k := Finset.filter_subset _ _
                  rw [← Finset.sum_subset hsubA]
                  · apply Finset.sum_congr rfl; intro S hS
                    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp (hsubA hS)).1
                    have hfS : f S = 1 := by simp [f, hS]
                    simp only [hfS, one_mul]
                    rw [← Finset.sum_filter]
                    congr 1
                    ext R; simp only [Finset.mem_filter, Finset.mem_powersetCard]
                    exact ⟨fun ⟨⟨_, hc⟩, hRS⟩ => ⟨hRS, hc⟩, fun ⟨hRS, hc⟩ => ⟨⟨hRS.trans hSU, hc⟩, hRS⟩⟩
                  · intro S _ hnot
                    apply Finset.sum_eq_zero; intro R _
                    simp [f, hnot]
    rw [hL, div_div, ← Finset.sum_div, div_div]
    have hch : (U.card - s).choose (k - s) * U.card.choose s = k.choose s * U.card.choose k := by
      have h := @Nat.choose_mul U.card k s hs_le
      linarith [mul_comm (U.card.choose k) (k.choose s),
        mul_comm (U.card.choose s) ((U.card - s).choose (k - s))]
    have hch_r : (((U.card - s).choose (k - s) : ℕ) : ℝ) * (U.card.choose s : ℝ) =
        (k.choose s : ℝ) * (U.card.choose k : ℝ) := by exact_mod_cast hch
    rw [hch_r]
  rw [hinner_eq]
  have hterm : ∀ S ∈ A, (9 / 10 : ℝ) ≤ (∑ R ∈ S.powersetCard s, downOp U k s g R) / (k.choose s : ℝ) := by
    intro S hS
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp (Finset.filter_subset _ _ hS)).1
    have hks_pos : (0 : ℝ) < (k.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs_le)
    have hnn_g : ∀ R ∈ S.powersetCard s, 0 ≤ downOp U k s g R := by
      intro R _
      unfold downOp
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => by simp only [g]; split_ifs <;> norm_num))
        (Nat.cast_nonneg _)
    have hsum_ge : ((S.powersetCard s).filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i)).card * (49 / 50 : ℝ) ≤
        ∑ R ∈ S.powersetCard s, downOp U k s g R := by
      calc (((S.powersetCard s).filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i)).card : ℝ) * (49 / 50 : ℝ)
          = ∑ _R ∈ (S.powersetCard s).filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i), (49 / 50 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ R ∈ (S.powersetCard s).filter (fun R => (4 : ℝ) ≤ ∑ i ∈ R, y i), downOp U k s g R := by
            apply Finset.sum_le_sum; intro R hR
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
            exact hup R (Finset.mem_powersetCard.mpr ⟨hR.1.1.trans hSU, hR.1.2⟩) hR.2
        _ ≤ ∑ R ∈ S.powersetCard s, downOp U k s g R :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun R hR _ => hnn_g R hR)
    have hd := hdown S hS
    rw [le_div_iff₀ hks_pos] at hd ⊢
    nlinarith
  have hsum_ge : (9 / 10 : ℝ) * (A.card : ℝ) ≤
      ∑ S ∈ A, (∑ R ∈ S.powersetCard s, downOp U k s g R) / (k.choose s : ℝ) := by
    calc (9 / 10 : ℝ) * (A.card : ℝ) = ∑ _S ∈ A, (9 / 10 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ A, (∑ R ∈ S.powersetCard s, downOp U k s g R) / (k.choose s : ℝ) :=
          Finset.sum_le_sum hterm
  have hNk_pos : (0 : ℝ) < ((U.powersetCard k).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hkm)
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hsum_ge hNk_pos.le

/-! ### Section 3: Cantelli Disjoint-Failure Bound for `S ∈ G \ A(M)` -/

/-- For any `S ∈ U.powersetCard k` with `∑_{i ∈ S} y i ≤ M = (1/2)*(n - k - 1)/(k - 1) - 1`,
at most `2/27` of the `(k - 1)`-subsets `T ⊆ U \ S` have `∑_{i ∈ T} y i < -1`. -/
lemma cantelli_disjoint_fail_bound {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hU : 200 * k - 1 ≤ U.card) (y : α → ℝ)
    (hy_sum : ∑ i ∈ U, y i = -1) (hy_sq : ∑ i ∈ U, (y i) ^ 2 ≤ 3)
    (S : Finset α) (hS : S ∈ U.powersetCard k)
    (hyS : ∑ i ∈ S, y i ≤ (1 / 2 : ℝ) * (((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1)) - 1) :
    letI := Classical.decPred (fun T : Finset α => ∑ i ∈ T, y i < -1)
    ((((U \ S).powersetCard (k - 1)).filter (fun T => ∑ i ∈ T, y i < -1)).card : ℝ) ≤
      (2 / 27 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
  classical
  rw [Finset.mem_powersetCard] at hS
  set W := U \ S
  have hW_card : W.card = U.card - k := by rw [Finset.card_sdiff_of_subset hS.1, hS.2]
  have hW2 : 2 ≤ W.card := by omega
  have hW1 : 1 ≤ W.card := by omega
  have hk1W : k - 1 ≤ W.card := by omega
  set ΩW := W.powersetCard (k - 1)
  have hΩW_card : ΩW.card = (U.card - k).choose (k - 1) := by
    rw [Finset.card_powersetCard, hW_card]
  have hΩW_ne : ΩW.Nonempty :=
    Finset.card_pos.mp (by rw [hΩW_card]; exact Nat.choose_pos (by omega))
  set NW : ℝ := (ΩW.card : ℝ)
  have hNW_pos : 0 < NW := Nat.cast_pos.mpr hΩW_ne.card_pos
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by positivity
  have hW1_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hW_r : (W.card : ℝ) = (U.card : ℝ) - (k : ℝ) := by
    rw [hW_card, Nat.cast_sub (by omega : k ≤ U.card)]
  have hsumW : ∑ i ∈ W, y i = -1 - ∑ i ∈ S, y i := by
    have hdisj : Disjoint W S := Finset.sdiff_disjoint
    have h := Finset.sum_union hdisj (f := y)
    rw [Finset.sdiff_union_of_subset hS.1, hy_sum] at h
    linarith
  have hsqW : ∑ i ∈ W, (y i) ^ 2 ≤ 3 := by
    calc ∑ i ∈ W, (y i) ^ 2 ≤ ∑ i ∈ U, (y i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
      _ ≤ 3 := hy_sq
  set μW : ℝ := (∑ T ∈ ΩW, ∑ i ∈ T, y i) / NW
  set vW : ℝ := (∑ T ∈ ΩW, ((∑ i ∈ T, y i) - μW) ^ 2) / NW
  have hμW_eq : μW = (((k - 1 : ℕ) : ℝ) / (W.card : ℝ)) * (-1 - ∑ i ∈ S, y i) := by
    have hm1 := subsetSum_moment_1 W (k - 1) hW1 hk1W y
    rw [hsumW] at hm1
    simpa only [μW, NW, ΩW, Finset.card_powersetCard] using hm1
  have hμW_ge : -(1 / 2 : ℝ) ≤ μW := by
    rw [hμW_eq, hW_r]
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    rw [hk1_cast]
    have h1 : -((1 / 2 : ℝ) * (((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1))) ≤ -1 - ∑ i ∈ S, y i := by
      linarith
    have h2 : (((k : ℝ) - 1) / ((U.card : ℝ) - (k : ℝ))) *
        (-((1 / 2 : ℝ) * (((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1)))) = -(1 / 2 : ℝ) := by
      field_simp [hk1_pos.ne', (show (U.card : ℝ) - (k : ℝ) ≠ 0 by linarith [hW_r, hW_pos])]
    calc -(1 / 2 : ℝ) = (((k : ℝ) - 1) / ((U.card : ℝ) - (k : ℝ))) *
            (-((1 / 2 : ℝ) * (((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1)))) := h2.symm
      _ ≤ (((k : ℝ) - 1) / ((U.card : ℝ) - (k : ℝ))) * (-1 - ∑ i ∈ S, y i) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hk1_pos.le (by linarith [hW_r, hW_pos]))
  have hvW_le : vW ≤ (1 / 50 : ℝ) := by
    have hvar := subsetSum_variance_le W (k - 1) hW2 hk1W y
    have hfac : ((k - 1 : ℕ) : ℝ) * ((W.card : ℝ) - ((k - 1 : ℕ) : ℝ)) /
        ((W.card : ℝ) * ((W.card : ℝ) - 1)) ≤ ((k - 1 : ℕ) : ℝ) / (W.card : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hW_pos hW1_pos) hW_pos]
      have hk1_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        exact_mod_cast this
      have hkw : 0 ≤ ((k - 1 : ℕ) : ℝ) * (W.card : ℝ) := by positivity
      nlinarith
    have hfrac_le : ((k - 1 : ℕ) : ℝ) / (W.card : ℝ) ≤ (1 / 198 : ℝ) := by
      rw [div_le_div_iff₀ hW_pos (by norm_num)]
      have h1 : 198 * (k - 1) ≤ W.card := by omega
      have h1r : (198 : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast h1
      linarith
    have hsq_nn : 0 ≤ ∑ i ∈ W, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc vW ≤ (((k - 1 : ℕ) : ℝ) / (W.card : ℝ)) * (∑ i ∈ W, (y i) ^ 2) :=
          hvar.trans (mul_le_mul_of_nonneg_right hfac hsq_nn)
      _ ≤ (1 / 198 : ℝ) * 3 := mul_le_mul hfrac_le hsqW hsq_nn (by norm_num)
      _ ≤ 1 / 50 := by norm_num
  have hcant := cantelli_neg_bound ΩW hΩW_ne (fun T => ∑ i ∈ T, y i) (1 / 2) (by norm_num)
  have hsub : (ΩW.filter (fun T => ∑ i ∈ T, y i < -1)).card ≤
      (ΩW.filter (fun T => (∑ i ∈ T, y i) - μW ≤ -(1 / 2 : ℝ))).card := by
    apply Finset.card_le_card; intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, by linarith⟩
  have hvW_nn : 0 ≤ vW := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNW_pos.le
  have hprob : ((ΩW.filter (fun T => ∑ i ∈ T, y i < -1)).card : ℝ) / NW ≤ (2 / 27 : ℝ) := by
    calc ((ΩW.filter (fun T => ∑ i ∈ T, y i < -1)).card : ℝ) / NW
        ≤ ((ΩW.filter (fun T => (∑ i ∈ T, y i) - μW ≤ -(1 / 2 : ℝ))).card : ℝ) / NW :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hNW_pos.le
      _ ≤ vW / (vW + (1 / 2 : ℝ) ^ 2) := hcant
      _ ≤ 2 / 27 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [div_le_iff₀ hNW_pos] at hprob
  simpa only [NW, hΩW_card] using hprob

/-! ### Section 4: 1-Layer Abel Closure for the Heavy-Positive Case -/

/-- Heavy-positive closure: if `k ≥ 2`, `200 * k ≤ |V|`, `i₀ ∈ V`, `y i₀ = 1`,
`∑_{i ∈ V \ {i₀}} y i = -1`, and `∑_{i ∈ V \ {i₀}} (y i)^2 ≤ 3`, then
`(V.card - 1).choose (k - 1) ≤ nonnegSubsetCountOn V k y`. -/
theorem mms_of_heavy_positive {α : Type*} [DecidableEq α] (V : Finset α) (k : ℕ)
    (hk : 2 ≤ k) (hn : 200 * k ≤ V.card) (i₀ : α) (hi₀ : i₀ ∈ V) (y : α → ℝ)
    (hyi : y i₀ = 1) (hy_sum : ∑ i ∈ V.erase i₀, y i = -1)
    (hy_sq : ∑ i ∈ V.erase i₀, (y i) ^ 2 ≤ 3) :
    (V.card - 1).choose (k - 1) ≤ nonnegSubsetCountOn V k y := by
  classical
  set U := V.erase i₀
  have hU_card : U.card = V.card - 1 := Finset.card_erase_of_mem hi₀
  have hU_big : 200 * k - 1 ≤ U.card := by omega
  have hkm : k ≤ U.card := by omega
  -- Split V into subsets containing i₀ and subsets avoiding i₀:
  set B := (U.powersetCard (k - 1)).filter (fun T => ∑ i ∈ T, y i < -1)
  set G := (U.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)
  have hsplit : nonnegSubsetCountOn V k y =
      ((U.powersetCard (k - 1)).filter (fun T => 0 ≤ y i₀ + ∑ i ∈ T, y i)).card +
      nonnegSubsetCountOn U k y := nonnegSubsetCountOn_split V k (by omega) i₀ hi₀ y
  have hpartB : ((U.powersetCard (k - 1)).filter (fun T => 0 ≤ y i₀ + ∑ i ∈ T, y i)).card +
      B.card = (V.card - 1).choose (k - 1) := by
    have hcomp : B = (U.powersetCard (k - 1)).filter (fun T => ¬ (0 ≤ y i₀ + ∑ i ∈ T, y i)) := by
      ext T; simp only [B, Finset.mem_filter, hyi, not_le]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard, hU_card]
  have hG_eq : G.card = nonnegSubsetCountOn U k y := (nonnegSubsetCountOn_eq_card_filter U k y).symm
  -- Suffices to show B.card ≤ G.card!
  suffices hBG : B.card ≤ G.card by omega
  -- Quick exit if G.card ≥ (1/10) * U.card.choose k:
  have hNk_pos : (0 : ℝ) < ((U.powersetCard k).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hkm)
  by_cases hG_large : (1 / 10 : ℝ) * ((U.powersetCard k).card : ℝ) ≤ (G.card : ℝ)
  · have hB_le : (B.card : ℝ) ≤ ((U.card).choose (k - 1) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard (k - 1) U)
    have hch_id : (k : ℝ) * ((U.card).choose k : ℝ) =
        (((U.card - (k - 1) : ℕ) : ℝ)) * ((U.card).choose (k - 1) : ℝ) := by
      have hk1 : (k - 1) + 1 = k := by omega
      have hnat := Nat.choose_succ_right_eq U.card (k - 1)
      rw [hk1] at hnat
      have hnat' : k * U.card.choose k = (U.card - (k - 1)) * U.card.choose (k - 1) := by
        linarith [mul_comm k (U.card.choose k), mul_comm (U.card.choose (k - 1)) (U.card - (k - 1))]
      exact_mod_cast hnat'
    have hratio : (10 : ℝ) * (k : ℝ) ≤ ((U.card - (k - 1) : ℕ) : ℝ) := by
      have : 10 * k ≤ U.card - (k - 1) := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [Finset.card_powersetCard] at hG_large
    have hG_ge : ((U.card).choose (k - 1) : ℝ) ≤ (G.card : ℝ) := by
      have hch_nn : (0 : ℝ) ≤ ((U.card).choose (k - 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hBG_r : (B.card : ℝ) ≤ (G.card : ℝ) := hB_le.trans hG_ge
    exact_mod_cast hBG_r
  · push Not at hG_large
    -- Define M = (1/2) * (U.card - k) / (k - 1) - 1 and A = {S ∈ U.powersetCard k | M < y(S)}
    set M : ℝ := (1 / 2 : ℝ) * (((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1)) - 1
    have hM_ge : (197 / 2 : ℝ) ≤ M := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hUk : (199 : ℝ) * ((k : ℝ) - 1) ≤ (U.card : ℝ) - (k : ℝ) := by
        have h1 : 199 * (k - 1) ≤ U.card - k := by omega
        have h1r : (199 : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ ((U.card - k : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hkm] at h1r
        push_cast at h1r; linarith
      have hfrac : (199 : ℝ) ≤ ((U.card : ℝ) - (k : ℝ)) / ((k : ℝ) - 1) := by
        rw [le_div_iff₀ hk1_pos]; linarith
      simp only [M]; linarith
    set A := (U.powersetCard k).filter (fun S => M < ∑ i ∈ S, y i)
    have hA_sub_G : A ⊆ G := by
      intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨hS.1, by linarith⟩
    -- Prove A.card ≤ (1 / 50) * G.card (either A = ∅ when 3k < M^2, or via Johnson contraction)
    have hA_le : (A.card : ℝ) ≤ (1 / 50 : ℝ) * (G.card : ℝ) := by
      by_cases hM_sq : M ^ 2 ≤ 3 * (k : ℝ)
      · have hstay := down_up_stay_prob U k hk hU_big y hy_sum hy_sq M hM_ge hM_sq
        obtain ⟨hs_ge, hs_le, hstay_ge⟩ := hstay
        set s := k / 10
        have hmix := centered_expander_mixing U k s hs_ge hs_le hkm A G
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        set N : ℝ := ((U.powersetCard k).card : ℝ)
        set pA : ℝ := (A.card : ℝ) / N
        set pG : ℝ := (G.card : ℝ) / N
        have hpA_nn : 0 ≤ pA := by positivity
        have hpG_nn : 0 ≤ pG := by positivity
        have hpG_lt : pG < 1 / 10 := by
          simp only [pG, N]; rw [div_lt_iff₀ hNk_pos]; linarith
        have hsk_le : (s : ℝ) / (k : ℝ) ≤ 1 / 10 := by
          have h1 : 10 * s ≤ k := by omega
          have h1r : (10 : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]; linarith
        have hineq : (9 / 10 : ℝ) * pA ≤ pA * pG + (1 / 10 : ℝ) * Real.sqrt (pA * pG) := by
          have h1 : (9 / 10 : ℝ) * pA ≤ pA * pG + ((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG) :=
            hstay_ge.trans hmix
          have h2 : ((s : ℝ) / (k : ℝ)) * Real.sqrt (pA * pG) ≤
              (1 / 10 : ℝ) * Real.sqrt (pA * pG) :=
            mul_le_mul_of_nonneg_right hsk_le (Real.sqrt_nonneg _)
          linarith
        have h8 : 8 * pA ≤ Real.sqrt (pA * pG) := by nlinarith
        have h64 : 64 * pA ^ 2 ≤ pA * pG := by
          have hsq := mul_self_le_mul_self (by positivity) h8
          rw [Real.mul_self_sqrt (mul_nonneg hpA_nn hpG_nn)] at hsq
          linarith
        have hpA_le : pA ≤ (1 / 50 : ℝ) * pG := by
          by_cases h0 : pA = 0
          · rw [h0]; positivity
          · have hpos : 0 < pA := lt_of_le_of_ne hpA_nn (Ne.symm h0)
            nlinarith
        simp only [pA, pG, N] at hpA_le
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hNk_pos] at hpA_le
        exact hpA_le
      · -- 3k < M^2 implies A = ∅ by Cauchy–Schwarz!
        push Not at hM_sq
        have hA_empty : A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) y
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hS.1.2] at hcs
          have hsqS : ∑ i ∈ S, (y i) ^ 2 ≤ 3 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hS.1.1 (fun _ _ _ => sq_nonneg _)).trans hy_sq
          have hM2 : M ^ 2 < (∑ i ∈ S, y i) ^ 2 := by nlinarith [hS.2]
          nlinarith
        rw [hA_empty, Finset.card_empty, Nat.cast_zero]
        positivity
    -- Abel double counting of disjoint pairs (T, S) ∈ B × G with Disjoint T S:
    set E : ℝ := ∑ T ∈ B, ((G.filter (fun S => Disjoint T S)).card : ℝ)
    -- Lower bound on E via weak_mms_finset on U \ T for every T ∈ B:
    have hE_lo : (B.card : ℝ) * ((9 / 20 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ)) ≤ E := by
      calc (B.card : ℝ) * ((9 / 20 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ))
          = ∑ _T ∈ B, (9 / 20 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ B, ((G.filter (fun S => Disjoint T S)).card : ℝ) := by
            apply Finset.sum_le_sum; intro T hT
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
            set UT := U \ T
            have hUT_card : UT.card = U.card - (k - 1) := by
              rw [Finset.card_sdiff_of_subset hT.1.1, hT.1.2]
            have hUT_big : 6 * k ≤ UT.card := by omega
            have hUT_sum : 0 ≤ ∑ i ∈ UT, y i := by
              have hdisj : Disjoint UT T := Finset.sdiff_disjoint
              have h := Finset.sum_union hdisj (f := y)
              rw [Finset.sdiff_union_of_subset hT.1.1, hy_sum] at h
              linarith [hT.2]
            have hwm := weak_mms_finset UT k hk hUT_big y hUT_sum
            have hUT_sub : UT.card - 1 = U.card - k := by omega
            rw [hUT_sub, nonnegSubsetCountOn_eq_card_filter] at hwm
            have hfilt_eq : (UT.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i) =
                G.filter (fun S => Disjoint T S) := by
              ext S
              simp only [G, UT, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_sdiff, disjoint_comm]
              tauto
            rw [hfilt_eq] at hwm
            exact hwm
    -- Upper bound on E by swapping the sum to S ∈ G and splitting into G \ A and A:
    have hE_swap : E = ∑ S ∈ G, ((B.filter (fun T => Disjoint T S)).card : ℝ) := by
      simp only [E]
      have h1 : ∀ T ∈ B, ((G.filter (fun S => Disjoint T S)).card : ℝ) =
          ∑ S ∈ G, if Disjoint T S then (1 : ℝ) else 0 := by
        intro T _; rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_const_zero, add_zero]
      have h2 : ∀ S ∈ G, ((B.filter (fun T => Disjoint T S)).card : ℝ) =
          ∑ T ∈ B, if Disjoint T S then (1 : ℝ) else 0 := by
        intro S _; rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_const_zero, add_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    have hE_hi : E ≤ (G.card : ℝ) * ((9 / 20 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ)) := by
      rw [hE_swap, ← Finset.sum_sdiff hA_sub_G]
      have h1 : ∑ S ∈ G \ A, ((B.filter (fun T => Disjoint T S)).card : ℝ) ≤
          ((G \ A).card : ℝ) * ((2 / 27 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ)) := by
        calc ∑ S ∈ G \ A, ((B.filter (fun T => Disjoint T S)).card : ℝ)
            ≤ ∑ _S ∈ G \ A, (2 / 27 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
              apply Finset.sum_le_sum; intro S hS
              rw [Finset.mem_sdiff] at hS
              have hSU : S ∈ U.powersetCard k := (Finset.mem_filter.mp hS.1).1
              have hyS : ∑ i ∈ S, y i ≤ M := by
                by_contra hlt; push Not at hlt
                exact hS.2 (Finset.mem_filter.mpr ⟨hSU, hlt⟩)
              have hcb := cantelli_disjoint_fail_bound U k hk hU_big y hy_sum hy_sq S hSU hyS
              have hfilt_eq : B.filter (fun T => Disjoint T S) =
                  ((U \ S).powersetCard (k - 1)).filter (fun T => ∑ i ∈ T, y i < -1) := by
                ext T
                simp only [B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
                tauto
              rw [hfilt_eq]
              exact hcb
          _ = ((G \ A).card : ℝ) * ((2 / 27 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ S ∈ A, ((B.filter (fun T => Disjoint T S)).card : ℝ) ≤
          (A.card : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
        calc ∑ S ∈ A, ((B.filter (fun T => Disjoint T S)).card : ℝ)
            ≤ ∑ _S ∈ A, (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
              apply Finset.sum_le_sum; intro S hS
              have hSU : S ∈ U.powersetCard k := (Finset.mem_filter.mp hS).1
              have hfilt_sub : B.filter (fun T => Disjoint T S) ⊆ (U \ S).powersetCard (k - 1) := by
                intro T hT
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hT
                rw [Finset.mem_powersetCard, Finset.subset_sdiff]
                exact ⟨⟨hT.1.1.1, hT.2⟩, hT.1.1.2⟩
              have hcard_le := (Finset.card_le_card hfilt_sub).trans_eq (by
                rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hSU).1,
                  (Finset.mem_powersetCard.mp hSU).2])
              exact_mod_cast hcard_le
          _ = (A.card : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hGA_le : ((G \ A).card : ℝ) ≤ (G.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      have hch_nn : (0 : ℝ) ≤ (((U.card - k).choose (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hfac_pos : (0 : ℝ) < (9 / 20 : ℝ) * (((U.card - k).choose (k - 1) : ℕ) : ℝ) := by
      have : 0 < (U.card - k).choose (k - 1) := Nat.choose_pos (by omega)
      positivity
    have hBG_r : (B.card : ℝ) ≤ (G.card : ℝ) := by nlinarith
    exact_mod_cast hBG_r

end MMSLinear
