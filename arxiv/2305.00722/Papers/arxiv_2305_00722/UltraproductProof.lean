module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00722.FundamentalEquation
public import Papers.arxiv_2305_00722.UltraproductSetup

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Standard Ultraproduct Proof of Jordan's Theorem (`arXiv:2305.00722`, Section 6)

Formalization of the Section 6 non-standard ultraproduct proof of Jordan's theorem and Jordan's
original non-standard formulation in Emmanuel Breuillard, *"An exposition of Jordan's original
proof of his theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$"*, `arXiv:2305.00722`
(`main.tex`, lines 567–588), building on
`Papers.arxiv_2305_00722.UltraproductSetup`:

1. **Non-standard contradiction & induction (`lines 577–581`)**:
   `jordan_bound_from_nonstandard_cancellation` and `jordanIndHyp_nonstandard`, translating
   Jordan's fundamental equation into a pseudofinite proportion equation in `Hyperreal` via
   `pseudoProp` / `pseudoCard`, eliminating the limited part via standard-part cancellation, and
   recovering eventual normality via `internalSubgroup_eventually_normal_of_normal`.
2. **Jordan's original formulation (`lines 577, 585–588`)**:
   `jordan_original_formulation` constructs the unique maximal nonstandard fan `InternalSubgroup
   F_seq` in `GL (Fin n) (UltraproductField K)` containing `InternalSubgroup (scalarSubgroup ∘ G)`,
   normal in `InternalSubgroup G`, and of limited hyperreal index in `G`.
3. **Algebraically closed ultraproduct specialization (`line 577`)**:
   `isDiagonalizable_of_finite_order_ultraproduct` and `jordan_original_formulation_of_isAlgClosed`
   wire `isAlgClosed_ultraproductField` and `isDiagonalizable_of_finite_order`.

## Main declarations

- `Papers.arxiv_2305_00722.jordan_bound_from_nonstandard_cancellation`
- `Papers.arxiv_2305_00722.jordanIndHyp_nonstandard`
- `Papers.arxiv_2305_00722.jordan_original_formulation`
- `Papers.arxiv_2305_00722.isDiagonalizable_of_finite_order_ultraproduct`
- `Papers.arxiv_2305_00722.jordan_original_formulation_of_isAlgClosed`

## Source correspondence

- `main.tex` (`arXiv:2305.00722`, Section 6,
  lines 567–588):
  - Lines 577–581: `jordan_bound_from_nonstandard_cancellation`, `jordanIndHyp_nonstandard`,
    `isDiagonalizable_of_finite_order_ultraproduct`, `jordan_original_formulation_of_isAlgClosed`.
  - Lines 585–588: `jordan_original_formulation`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped BigOperators Papers.arxiv_2305_00722

namespace Papers.arxiv_2305_00722

/-! ### 1. Non-Standard Cancellation and Induction Proof of Jordan's Theorem -/

section NonstandardInduction

private lemma hyperreal_ofSeq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    Hyperreal.ofSeq (fun m ↦ ∑ i ∈ s, f i m) = ∑ i ∈ s, Hyperreal.ofSeq (fun m ↦ f i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    change Hyperreal.ofSeq (fun m ↦ ∑ i ∈ insert a s, f i m) =
      Hyperreal.ofSeq (fun m ↦ f a m + ∑ i ∈ s, f i m)
    congr 1; ext m; exact Finset.sum_insert ha

private structure JordanFundData {n : ℕ} {K : Type*} [Field K]
    (G : Subgroup (GL (Fin n) K)) (M N₀ B_cnt B₀ : ℕ) where
  k₁ : ℕ
  k₂ : ℕ
  k₃ : ℕ
  lam : ℕ → ℕ
  nu : ℕ → ℕ
  mu : ℕ → ℕ
  omega : ℕ → ℕ
  q : ℕ → ℕ
  ℱ : ℕ → Subgroup (GL (Fin n) K)
  hg_pos : 1 ≤ (scalarSubgroup G).relIndex G
  hlam_bd : ∀ i < k₁, 1 ≤ lam i ∧ lam i ≤ n * N₀
  hnumu_bd : ∀ i < k₂, 1 ≤ nu i ∧ nu i ≤ N₀ ∧ 1 ≤ mu i ∧ mu i ≤ B₀
  hq_bd : ∀ i < k₃, 1 ≤ omega i ∧ omega i ≤ n.factorial ∧ 2 * omega i ≤ q i ∧
    q i ∣ (scalarSubgroup G).relIndex G ∧ IsMaximalMFan M G (ℱ i) ∧ scalarSubgroup G < ℱ i ∧
    q i = (scalarSubgroup G).relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ∧
    (ℱ i).relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ≤ B₀
  hk_bd : k₁ + k₂ + k₃ ≤ B_cnt
  hfund_eq : (Nat.card G : ℚ) = (Nat.card (scalarSubgroup G) : ℚ) +
    (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) +
    (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) +
    (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₃, (1 / (omega i : ℚ) - 1 / (q i : ℚ)))

/-- Non-standard contradiction step in Jordan's theorem (`arXiv:2305.00722`, Section 6):
if `hn : 2 ≤ n` and `hIH` gives the induction hypothesis in dimensions `< n`, then no sequence of
finite subgroups `G m ≤ GL (Fin n) (K m)` of diagonalizable elements can lack a uniform bound on
the index of a normal abelian subgroup. -/
theorem jordan_bound_from_nonstandard_cancellation.{u} {n : ℕ} (hn : 2 ≤ n)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    {K : ℕ → Type u} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) [∀ m, Finite (G m)]
    (hdiag : ∀ m, ∀ g ∈ G m, (g : Matrix (Fin n) (Fin n) (K m)).IsDiagonalizable)
    (hno_bound : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter,
      ∀ A : Subgroup (G m), A.Normal → IsMulCommutative A → B < A.index) :
    False := by
  classical
  let M : ℕ := jordanStepM M_prev N_prev n
  let N₀ : ℕ := jordanStepFanIndex N_prev n M
  let B_cnt : ℕ := 2 * n.factorial * N₀
  let B₀ : ℕ := n.factorial * N₀
  have hfund_all : ∀ m : ℕ, Nonempty (JordanFundData (G m) M N₀ B_cnt B₀) := fun m ↦ by
    obtain ⟨k₁, k₂, k₃, lam, nu, mu, omega, q, ℱ, _, _, h1, _, h3, h4, h5, h6,
        _, _, _, _, hfund, _, _⟩ :=
      jordan_fundamental_equation hn (G m) (hdiag m) hIH le_rfl
    refine ⟨⟨k₁, k₂, k₃, lam, nu, mu, omega, q, ℱ, h1, h3, h4, fun i hi ↦ ?_, h6, hfund⟩⟩
    have h := h5 i hi
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  let D : ∀ m, JordanFundData (G m) M N₀ B_cnt B₀ := fun m ↦ Classical.choice (hfund_all m)
  obtain ⟨k₁₀, hk₁_ev⟩ := eventually_eq_const_of_eventually_le_nat B_cnt
    (q_seq := fun m ↦ (D m).k₁) (Eventually.of_forall fun m ↦ by have := (D m).hk_bd; omega)
  obtain ⟨k₂₀, hk₂_ev⟩ := eventually_eq_const_of_eventually_le_nat B_cnt
    (q_seq := fun m ↦ (D m).k₂) (Eventually.of_forall fun m ↦ by have := (D m).hk_bd; omega)
  obtain ⟨k₃₀, hk₃_ev⟩ := eventually_eq_const_of_eventually_le_nat B_cnt
    (q_seq := fun m ↦ (D m).k₃) (Eventually.of_forall fun m ↦ by have := (D m).hk_bd; omega)
  have hlam_ev : ∀ i : Fin B_cnt, ∃ l : ℕ, ∀ᶠ m in NonstandardFilter,
      (if i.1 < (D m).k₁ then (D m).lam i.1 else 1) = l := fun i ↦
    eventually_eq_const_of_eventually_le_nat (max 1 (n * N₀)) (Eventually.of_forall fun m ↦ by
      split_ifs with hi
      · exact ((D m).hlam_bd i.1 hi).2.trans (le_max_right _ _)
      · exact le_max_left _ _)
  have hnu_ev : ∀ i : Fin B_cnt, ∃ ν : ℕ, ∀ᶠ m in NonstandardFilter,
      (if i.1 < (D m).k₂ then (D m).nu i.1 else 1) = ν := fun i ↦
    eventually_eq_const_of_eventually_le_nat (max 1 N₀) (Eventually.of_forall fun m ↦ by
      split_ifs with hi
      · exact ((D m).hnumu_bd i.1 hi).2.1.trans (le_max_right _ _)
      · exact le_max_left _ _)
  have hmu_ev : ∀ i : Fin B_cnt, ∃ μ : ℕ, ∀ᶠ m in NonstandardFilter,
      (if i.1 < (D m).k₂ then (D m).mu i.1 else 1) = μ := fun i ↦
    eventually_eq_const_of_eventually_le_nat (max 1 B₀) (Eventually.of_forall fun m ↦ by
      split_ifs with hi
      · exact ((D m).hnumu_bd i.1 hi).2.2.2.trans (le_max_right _ _)
      · exact le_max_left _ _)
  have homega_ev : ∀ i : Fin B_cnt, ∃ ω : ℕ, ∀ᶠ m in NonstandardFilter,
      (if i.1 < (D m).k₃ then (D m).omega i.1 else 1) = ω := fun i ↦
    eventually_eq_const_of_eventually_le_nat (max 1 n.factorial) (Eventually.of_forall fun m ↦ by
      split_ifs with hi
      · exact ((D m).hq_bd i.1 hi).2.1.trans (le_max_right _ _)
      · exact le_max_left _ _)
  choose lam₀ hlam₀_ev using hlam_ev
  choose nu₀ hnu₀_ev using hnu_ev
  choose mu₀ hmu₀_ev using hmu_ev
  choose omega₀ homega₀_ev using homega_ev
  let r_rat : ℚ :=
    (∑ i ∈ Finset.range k₁₀, if hi : i < B_cnt then (1 : ℚ) / (lam₀ ⟨i, hi⟩ : ℚ) else 0) +
    (∑ i ∈ Finset.range k₂₀,
      if hi : i < B_cnt then (nu₀ ⟨i, hi⟩ : ℚ) / (mu₀ ⟨i, hi⟩ : ℚ) else 0)
  let r'_rat : ℚ :=
    ∑ i ∈ Finset.range k₃₀, if hi : i < B_cnt then (1 : ℚ) / (omega₀ ⟨i, hi⟩ : ℚ) else 0
  let r'' : ℝ := 1 - ((r_rat : ℝ) + (r'_rat : ℝ))
  let F_seq : Fin k₃₀ → ∀ m, Subgroup (GL (Fin n) (K m)) := fun i m ↦
    if i.1 < (D m).k₃ then (D m).ℱ i.1 else scalarSubgroup (G m)
  have hF_le : ∀ i m, F_seq i m ≤ G m := fun i m ↦ by
    dsimp only [F_seq]; split_ifs with hi
    · exact ((D m).hq_bd i.1 hi).2.2.2.2.1.1
    · exact scalarSubgroup_le_self (G m)
  have hF_abelian : ∀ i m, ∀ a ∈ F_seq i m, ∀ b ∈ F_seq i m, a * b = b * a :=
      fun i m a ha b hb ↦ by
    dsimp only [F_seq] at ha hb; split_ifs at ha hb with hi
    · have hcomm := IsMFan.isMulCommutative (((D m).hq_bd i.1 hi).2.2.2.2.1.2.1)
      exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    · exact scalarSubgroup_commute_gl ha b
  have hΦ_le_N : ∀ i m,
      (scalarSubgroup (G m)).subgroupOf (G m) ≤ relativeNormalizer (G m) (F_seq i m) := by
    intro i m ⟨z, hzG⟩ hzΦ
    have hzΦ' : z ∈ scalarSubgroup (G m) := hzΦ
    rw [Subgroup.mem_normalizer_iff]
    intro ⟨f, hfG⟩
    change f ∈ F_seq i m ↔ z * f * z⁻¹ ∈ F_seq i m
    rw [scalarSubgroup_commute_gl hzΦ' f, mul_assoc, mul_inv_cancel, mul_one]
  have hF_bound : ∀ i : Fin k₃₀, ∀ᶠ m in NonstandardFilter,
      ((F_seq i m).subgroupOf (G m)).relIndex (relativeNormalizer (G m) (F_seq i m)) ≤ B₀ := by
    intro i
    filter_upwards [hk₃_ev] with m hkm
    have hi : i.1 < (D m).k₃ := hkm.symm ▸ i.2
    have hF_eq : F_seq i m = (D m).ℱ i.1 := by simp [F_seq, hi]
    have hℱ_le : (D m).ℱ i.1 ≤ G m := by simpa [hF_eq] using hF_le i m
    rw [hF_eq, relativeNormalizer_eq_subgroupOf hℱ_le, Subgroup.relIndex_subgroupOf inf_le_left]
    exact ((D m).hq_bd i.1 hi).2.2.2.2.2.2.2
  have hF_dvd : ∀ i : Fin k₃₀, ∀ᶠ m in NonstandardFilter,
      0 < ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
        (relativeNormalizer (G m) (F_seq i m)) ∧
      ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
        (relativeNormalizer (G m) (F_seq i m)) ∣
          ((scalarSubgroup (G m)).subgroupOf (G m)).index := by
    intro i
    filter_upwards [hk₃_ev] with m hkm
    have hi : i.1 < (D m).k₃ := hkm.symm ▸ i.2
    have hF_eq : F_seq i m = (D m).ℱ i.1 := by simp [F_seq, hi]
    have hℱ_le : (D m).ℱ i.1 ≤ G m := by simpa [hF_eq] using hF_le i m
    have hrel_eq : ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
        (relativeNormalizer (G m) (F_seq i m)) = (D m).q i.1 := by
      rw [hF_eq, relativeNormalizer_eq_subgroupOf hℱ_le, Subgroup.relIndex_subgroupOf inf_le_left]
      exact (((D m).hq_bd i.1 hi).2.2.2.2.2.2.1).symm
    rw [hrel_eq]
    have hi_prop := (D m).hq_bd i.1 hi
    have h_om := hi_prop.1
    have h_2om := hi_prop.2.2.1
    exact ⟨by omega, hi_prop.2.2.2.1⟩
  have hev_all : ∀ᶠ m in NonstandardFilter,
      (D m).k₁ = k₁₀ ∧ (D m).k₂ = k₂₀ ∧ (D m).k₃ = k₃₀ ∧
      (∀ i : Fin B_cnt, (if i.1 < (D m).k₁ then (D m).lam i.1 else 1) = lam₀ i) ∧
      (∀ i : Fin B_cnt, (if i.1 < (D m).k₂ then (D m).nu i.1 else 1) = nu₀ i) ∧
      (∀ i : Fin B_cnt, (if i.1 < (D m).k₂ then (D m).mu i.1 else 1) = mu₀ i) ∧
      (∀ i : Fin B_cnt, (if i.1 < (D m).k₃ then (D m).omega i.1 else 1) = omega₀ i) := by
    filter_upwards [hk₁_ev, hk₂_ev, hk₃_ev, Filter.eventually_all.mpr hlam₀_ev,
      Filter.eventually_all.mpr hnu₀_ev, Filter.eventually_all.mpr hmu₀_ev,
      Filter.eventually_all.mpr homega₀_ev] with m h1 h2 h3 hl hn_ hmu_ ho_
    exact ⟨h1, h2, h3, hl, hn_, hmu_, ho_⟩
  have hprop_ev : ∀ᶠ m in NonstandardFilter,
      (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℝ) /
        (Nat.card (⊤ : Subgroup (G m)) : ℝ) =
      r'' + ∑ i : Fin k₃₀,
        (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℝ) /
          (Nat.card (relativeNormalizer (G m) (F_seq i m)) : ℝ) := by
    filter_upwards [hev_all] with m ⟨hk1, hk2, hk3, hl, hnu_, hmu_, ho_⟩
    have hk_sum : (D m).k₁ + (D m).k₂ + (D m).k₃ ≤ B_cnt := (D m).hk_bd
    have hk₁_le : k₁₀ ≤ B_cnt := by omega
    have hk₂_le : k₂₀ ≤ B_cnt := by omega
    have hk₃_le : k₃₀ ≤ B_cnt := by omega
    have hG_ne : (Nat.card (G m) : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
    have hΦ_card : Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) =
        Nat.card (scalarSubgroup (G m)) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (scalarSubgroup_le_self (G m))).toEquiv
    have htop_card : Nat.card (⊤ : Subgroup (G m)) = Nat.card (G m) :=
      Nat.card_congr (Equiv.Set.univ (G m))
    have hmul_eq : (Nat.card (G m) : ℚ) * (1 : ℚ) =
        (Nat.card (G m) : ℚ) *
          ((Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℚ) /
            (Nat.card (⊤ : Subgroup (G m)) : ℚ) +
          (∑ i ∈ Finset.range (D m).k₁, (1 : ℚ) / ((D m).lam i : ℚ)) +
          (∑ i ∈ Finset.range (D m).k₂, ((D m).nu i : ℚ) / ((D m).mu i : ℚ)) +
          (∑ i ∈ Finset.range (D m).k₃,
            ((1 : ℚ) / ((D m).omega i : ℚ) - (1 : ℚ) / ((D m).q i : ℚ)))) := by
      rw [mul_one, mul_add, mul_add, mul_add, hΦ_card, htop_card, mul_div_cancel₀ _ hG_ne]
      exact (D m).hfund_eq
    have hdiv := mul_left_cancel₀ hG_ne hmul_eq
    have hsum1 : ∑ i ∈ Finset.range (D m).k₁, (1 : ℚ) / ((D m).lam i : ℚ) =
        ∑ i ∈ Finset.range k₁₀,
          if hi : i < B_cnt then (1 : ℚ) / (lam₀ ⟨i, hi⟩ : ℚ) else 0 := by
      rw [hk1]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi_lt : i < B_cnt := (Finset.mem_range.mp hi_mem).trans_le hk₁_le
      have hi_k1 : i < (D m).k₁ := hk1.symm ▸ Finset.mem_range.mp hi_mem
      have hli := hl ⟨i, hi_lt⟩
      simp only [hi_k1, ↓reduceIte] at hli; simp only [hi_lt, ↓reduceDIte, hli]
    have hsum2 : ∑ i ∈ Finset.range (D m).k₂, ((D m).nu i : ℚ) / ((D m).mu i : ℚ) =
        ∑ i ∈ Finset.range k₂₀,
          if hi : i < B_cnt then (nu₀ ⟨i, hi⟩ : ℚ) / (mu₀ ⟨i, hi⟩ : ℚ) else 0 := by
      rw [hk2]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi_lt : i < B_cnt := (Finset.mem_range.mp hi_mem).trans_le hk₂_le
      have hi_k2 : i < (D m).k₂ := hk2.symm ▸ Finset.mem_range.mp hi_mem
      have hnui := hnu_ ⟨i, hi_lt⟩; have hmui := hmu_ ⟨i, hi_lt⟩
      simp only [hi_k2, ↓reduceIte] at hnui hmui; simp only [hi_lt, ↓reduceDIte, hnui, hmui]
    have hsum3_omega : ∑ i ∈ Finset.range (D m).k₃, (1 : ℚ) / ((D m).omega i : ℚ) = r'_rat := by
      rw [hk3]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi_lt : i < B_cnt := (Finset.mem_range.mp hi_mem).trans_le hk₃_le
      have hi_k3 : i < (D m).k₃ := hk3.symm ▸ Finset.mem_range.mp hi_mem
      have hoi := ho_ ⟨i, hi_lt⟩
      simp only [hi_k3, ↓reduceIte] at hoi; simp only [hi_lt, ↓reduceDIte, hoi]
    have hsum3_q : ∑ i ∈ Finset.range (D m).k₃, (1 : ℚ) / ((D m).q i : ℚ) =
        ∑ i : Fin k₃₀,
          (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℚ) /
            (Nat.card (relativeNormalizer (G m) (F_seq i m)) : ℚ) := by
      rw [hk3, ← Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℚ) / ((D m).q i : ℚ)) k₃₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < (D m).k₃ := hk3.symm ▸ i.2
      have hF_eq : F_seq i m = (D m).ℱ i.1 := by simp [F_seq, hi]
      have hℱ_le : (D m).ℱ i.1 ≤ G m := by simpa [hF_eq] using hF_le i m
      have hrel_eq : ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
          (relativeNormalizer (G m) (F_seq i m)) = (D m).q i.1 := by
        rw [hF_eq, relativeNormalizer_eq_subgroupOf hℱ_le, Subgroup.relIndex_subgroupOf inf_le_left]
        exact (((D m).hq_bd i.1 hi).2.2.2.2.2.2.1).symm
      have hmul_rel : (D m).q i.1 * Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) =
          Nat.card (relativeNormalizer (G m) (F_seq i m)) := by
        rw [← hrel_eq]
        simpa [inf_of_le_left (hΦ_le_N i m)] using
          Subgroup.relIndex_mul_card ((scalarSubgroup (G m)).subgroupOf (G m))
            (relativeNormalizer (G m) (F_seq i m))
      have h_om := ((D m).hq_bd i.1 hi).1
      have h_2om := ((D m).hq_bd i.1 hi).2.2.1
      have hq_pos : 0 < (D m).q i.1 := by omega
      have hN_pos : 0 < Nat.card (relativeNormalizer (G m) (F_seq i m)) := Nat.card_pos
      rw [div_eq_div_iff (Nat.cast_pos.mpr hq_pos).ne' (Nat.cast_pos.mpr hN_pos).ne',
        one_mul, mul_comm]
      exact_mod_cast hmul_rel.symm
    rw [Finset.sum_sub_distrib, hsum1, hsum2, hsum3_omega, hsum3_q] at hdiv
    have hrat : (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℚ) /
          (Nat.card (⊤ : Subgroup (G m)) : ℚ) =
        (1 - (r_rat + r'_rat)) + ∑ i : Fin k₃₀,
          (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℚ) /
            (Nat.card (relativeNormalizer (G m) (F_seq i m)) : ℚ) := by
      have hr : r_rat =
          (∑ i ∈ Finset.range k₁₀,
            if hi : i < B_cnt then (1 : ℚ) / (lam₀ ⟨i, hi⟩ : ℚ) else 0) +
          (∑ i ∈ Finset.range k₂₀,
            if hi : i < B_cnt then (nu₀ ⟨i, hi⟩ : ℚ) / (mu₀ ⟨i, hi⟩ : ℚ) else 0) := rfl
      linarith only [hdiv, hr]
    have hreal := congrArg (Rat.cast : ℚ → ℝ) hrat
    push_cast at hreal
    simpa [r''] using hreal
  have hpseudo :
      pseudoProp (fun m ↦ G m) (fun m ↦ (scalarSubgroup (G m)).subgroupOf (G m)) =
      (r'' : Hyperreal) + ∑ i : Fin k₃₀,
        pseudoCard (fun m ↦ (scalarSubgroup (G m)).subgroupOf (G m)) /
          pseudoCard (fun m ↦ relativeNormalizer (G m) (F_seq i m)) := by
    simp only [pseudoProp_def, pseudoCard_def]
    change Hyperreal.ofSeq (fun m ↦
        (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℝ) /
          (Nat.card (⊤ : Subgroup (G m)) : ℝ)) =
      (r'' : Hyperreal) + ∑ i : Fin k₃₀, Hyperreal.ofSeq (fun m ↦
        (Nat.card ((scalarSubgroup (G m)).subgroupOf (G m)) : ℝ) /
          (Nat.card (relativeNormalizer (G m) (F_seq i m)) : ℝ))
    rw [← hyperreal_ofSeq_sum]
    exact Filter.Germ.coe_eq.mpr hprop_ev
  have hclass : (1 : Hyperreal) /
      Hyperreal.ofSeq (fun m ↦ (((scalarSubgroup (G m)).subgroupOf (G m)).index : ℝ)) =
      (r'' : Hyperreal) + ∑ i : Fin k₃₀, (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦
        (((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
          (relativeNormalizer (G m) (F_seq i m)) : ℝ)) := by
    rw [inv_scalarSubgroup_index_eq_pseudoProp G]
    refine hpseudo.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (inv_relIndex_eq_pseudoCard_div _ _ (Eventually.of_forall (hΦ_le_N i))).symm
  have hg_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter,
      B < ((scalarSubgroup (G m)).subgroupOf (G m)).index := by
    intro B
    filter_upwards [hno_bound B] with m hm
    refine hm ((scalarSubgroup (G m)).subgroupOf (G m)) ⟨fun ⟨z, hzG⟩ hzΦ ⟨g, hgG⟩ ↦ ?_⟩ ?_
    · have hzΦ' : z ∈ scalarSubgroup (G m) := hzΦ
      have hconj : g * z * g⁻¹ = z := by
        rw [mul_assoc, scalarSubgroup_commute_gl hzΦ' g⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      change g * z * g⁻¹ ∈ scalarSubgroup (G m)
      rwa [hconj]
    · refine ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
      exact scalarSubgroup_commute_gl a.2 b.1.1
  obtain ⟨i₀, hidx_ev, hnorm_hat⟩ :=
    eventually_normal_and_bounded_index_of_nonstandard_class_eq
      G hg_inf F_seq hF_le hF_bound hF_dvd hclass
  have hnorm_ev : ∀ᶠ m in NonstandardFilter, ((F_seq i₀ m).subgroupOf (G m)).Normal :=
    internalSubgroup_eventually_normal_of_normal
      (Eventually.of_forall fun m ↦ hF_le i₀ m) hnorm_hat
  obtain ⟨m, hgt, hidx_m, hnorm_m⟩ := ((hno_bound B₀).and (hidx_ev.and hnorm_ev)).exists
  have hcomm_i₀ : IsMulCommutative ((F_seq i₀ m).subgroupOf (G m)) :=
    ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (hF_abelian i₀ m a.1 a.2 b.1 b.2))⟩⟩
  exact (hgt ((F_seq i₀ m).subgroupOf (G m)) hnorm_m hcomm_i₀).not_ge hidx_m

private structure JordanCounterex.{u} (n m : ℕ) : Type (u + 1) where
  K : Type u
  instField : Field K
  G : Subgroup (GL (Fin n) K)
  instFinite : Finite G
  hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable
  hnoA : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → m < A.index

private lemma equivalence_of_normal_subgroup {n J M : ℕ} {K : Type*} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (A : Subgroup G) (hAnorm : A.Normal) (hAcomm : IsMulCommutative A)
    (hAidx : A.index ≤ J) (hM2 : 2 ≤ M) (hJM : J < M) :
    ∃ ℱ : Subgroup (GL (Fin n) K),
      IsMaximalMFan M G ℱ ∧
      (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M G F' → F' = ℱ) ∧
      ℱ.relIndex G ≤ J * (M - 1) ^ (n - 1) := by
  let A_amb : Subgroup (GL (Fin n) K) := A.map G.subtype
  have hAG : A_amb ≤ G := Subgroup.map_subtype_le A
  have hA_amb_comm : IsMulCommutative A_amb := by
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact congrArg (Subtype.val : G → GL (Fin n) K)
      (congrArg (Subtype.val : A → G) (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
  have hmem_amb : ∀ y : GL (Fin n) K,
      y ∈ A_amb ↔ ∃ hy : y ∈ G, (⟨y, hy⟩ : G) ∈ A := fun y ↦
    ⟨fun ⟨a, ha, ha_eq⟩ ↦ ⟨ha_eq ▸ a.2, by simpa [← ha_eq] using ha⟩,
     fun ⟨hy, ha⟩ ↦ ⟨⟨y, hy⟩, ha, rfl⟩⟩
  have hA_amb_norm : G ≤ Subgroup.normalizer (A_amb : Set (GL (Fin n) K)) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hmem_amb, hmem_amb]
    refine ⟨fun ⟨hxG, hxA⟩ ↦ ?_, fun ⟨hgxG, hgxA⟩ ↦ ?_⟩
    · refine ⟨G.mul_mem (G.mul_mem hg hxG) (G.inv_mem hg), ?_⟩
      exact hAnorm.conj_mem ⟨x, hxG⟩ hxA ⟨g, hg⟩
    · have hxG : x ∈ G := by
        simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hg) hgxG) hg
      refine ⟨hxG, ?_⟩
      have hconj := hAnorm.conj_mem ⟨g * x * g⁻¹, hgxG⟩ hgxA ⟨g, hg⟩⁻¹
      have heq : (⟨g, hg⟩⁻¹ * ⟨g * x * g⁻¹, hgxG⟩ * (⟨g, hg⟩⁻¹)⁻¹ : G) = ⟨x, hxG⟩ := by
        ext1; simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group
      rwa [heq] at hconj
  have hA_amb_idx : A_amb.relIndex G ≤ J := by
    have hsub : A_amb.subgroupOf G = A := by
      ext ⟨g, hg⟩
      change g ∈ A_amb ↔ (⟨g, hg⟩ : G) ∈ A
      rw [hmem_amb]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hg, h⟩⟩
    change (A_amb.subgroupOf G).index ≤ J
    rw [hsub]
    exact hAidx
  obtain ⟨_, _, _, _, hmaxℱ, huniqℱ, _, hℱ_idx⟩ :=
    equivalence_main1_to_main2 G A_amb hdiag hAG hA_amb_norm hA_amb_idx hM2 hJM
  exact ⟨_, hmaxℱ, huniqℱ, hℱ_idx⟩

/-- Non-standard induction proof of Jordan's theorem (`arXiv:2305.00722`, Section 6):
for every dimension `n : ℕ` and every universe `u`, there exist `M N : ℕ` satisfying
`JordanIndHyp.{u} n M N`. -/
theorem jordanIndHyp_nonstandard.{u} (n : ℕ) : ∃ M N : ℕ, JordanIndHyp.{u} n M N := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨2, 1, jordanIndHyp_zero.{u}⟩
    · exact ⟨2, 1, jordanIndHyp_one.{u}⟩
    · have hih_ex : ∀ r, ∃ M N : ℕ, r < m + 2 → JordanIndHyp.{u} r M N := fun r ↦ by
        by_cases hr : r < m + 2
        · obtain ⟨M, N, hMN⟩ := ih r hr
          exact ⟨M, N, fun _ ↦ hMN⟩
        · exact ⟨2, 1, fun h ↦ absurd h hr⟩
      choose M_prev N_prev hIH_all using hih_ex
      have hIH : ∀ r, 0 < r → r < m + 2 → JordanIndHyp.{u} r (M_prev r) (N_prev r) :=
        fun r _ hr ↦ hIH_all r hr
      have hexJ : ∃ J : ℕ,
          ∀ (K : Type u) [Field K] (G : Subgroup (GL (Fin (m + 2)) K)) [Finite G],
            (∀ g ∈ G, (g : Matrix (Fin (m + 2)) (Fin (m + 2)) K).IsDiagonalizable) →
            ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ J := by
        by_contra hno
        push Not at hno
        have hcx : ∀ k : ℕ, Nonempty (JordanCounterex.{u} (m + 2) k) := fun k ↦ by
          obtain ⟨K, instF, G, instFin, hdiag, hnoA⟩ := hno k
          exact ⟨⟨K, instF, G, instFin, hdiag, hnoA⟩⟩
        let C : ∀ k : ℕ, JordanCounterex.{u} (m + 2) k := fun k ↦ Classical.choice (hcx k)
        let _ : ∀ k, Field (C k).K := fun k ↦ (C k).instField
        let _ : ∀ k, Finite (C k).G := fun k ↦ (C k).instFinite
        have hno_bound : ∀ B : ℕ, ∀ᶠ k in NonstandardFilter,
            ∀ A : Subgroup (C k).G, A.Normal → IsMulCommutative A → B < A.index := fun B ↦ by
          have hmem : ∀ᶠ k in NonstandardFilter, B < k := by
            apply Filter.mem_hyperfilter_of_finite_compl
            exact (Set.finite_Iic B).subset fun k hk ↦ by simpa [Set.mem_compl_iff] using hk
          exact hmem.mono fun k hk A hAnorm hAcomm ↦ hk.trans ((C k).hnoA A hAnorm hAcomm)
        exact jordan_bound_from_nonstandard_cancellation.{u} (by omega : 2 ≤ m + 2)
          hIH (fun k ↦ (C k).G) (fun k ↦ (C k).hdiag) hno_bound
      obtain ⟨J, hJ⟩ := hexJ
      let J' : ℕ := max 1 J
      let M : ℕ := max 2 (J' + 1)
      let N : ℕ := J' * (M - 1) ^ (m + 1)
      have hM2 : 2 ≤ M := le_max_left 2 _
      have hJM : J' < M := lt_of_lt_of_le (Nat.lt_succ_self J') (le_max_right 2 _)
      have hN1 : 1 ≤ N := Nat.mul_pos (le_max_left 1 J) (Nat.one_le_pow _ _ (by omega))
      refine ⟨M, N, hM2, hN1, ?_⟩
      intro K _ G _ hdiag
      obtain ⟨A, hAnorm, hAcomm, hAidx⟩ := hJ K G hdiag
      exact equivalence_of_normal_subgroup G hdiag A hAnorm hAcomm
        (hAidx.trans (le_max_right 1 J)) hM2 hJM

end NonstandardInduction

/-! ### 2. Basis-Independent Cutoff Subgroups and Nonstandard Fan Helpers -/

section CutoffAndComparison

private def jointEigenspace {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) (χ : H →* Kˣ) : Submodule K (Fin n → K) :=
  ⨅ h : H, Module.End.eigenspace (h.1 : Matrix (Fin n) (Fin n) K).mulVecLin (χ h : K)

private lemma mem_jointEigenspace_iff {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (GL (Fin n) K)} {χ : H →* Kˣ} {v : Fin n → K} :
    v ∈ jointEigenspace H χ ↔
      ∀ h : H, (h.1 : Matrix (Fin n) (Fin n) K) *ᵥ v = (χ h : K) • v := by
  simp only [jointEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply]

private def conjAutOfNormalizer {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (GL (Fin n) K)} {γ : GL (Fin n) K}
    (hγ : γ ∈ Subgroup.normalizer (H : Set (GL (Fin n) K))) : H ≃* H where
  toFun h := ⟨γ * h.1 * γ⁻¹, (Subgroup.mem_normalizer_iff.mp hγ _).mp h.2⟩
  invFun h :=
    ⟨γ⁻¹ * h.1 * γ,
      (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem hγ) _).mp h.2⟩
  left_inv h := Subtype.ext (by group)
  right_inv h := Subtype.ext (by group)
  map_mul' h₁ h₂ := Subtype.ext (by simp [mul_assoc])

private lemma jointEigenspace_conj_ne_bot {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (GL (Fin n) K)} {γ : GL (Fin n) K}
    (hγ : γ ∈ Subgroup.normalizer (H : Set (GL (Fin n) K)))
    {χ : H →* Kˣ} (hne : jointEigenspace H χ ≠ ⊥) :
    jointEigenspace H (χ.comp (conjAutOfNormalizer hγ).toMonoidHom) ≠ ⊥ := by
  have hex : ∃ v : Fin n → K, v ∈ jointEigenspace H χ ∧ v ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; rw [Submodule.eq_bot_iff]; exact hall
  obtain ⟨v, hv, hv0⟩ := hex
  let w : Fin n → K := (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| by
    have hmul : (γ : Matrix (Fin n) (Fin n) K) *ᵥ w = 0 := by rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at hmul
  intro hbot; apply hw0; rw [Submodule.eq_bot_iff] at hbot
  refine hbot w (mem_jointEigenspace_iff.mpr fun h ↦ ?_)
  have hv_h := mem_jointEigenspace_iff.mp hv (conjAutOfNormalizer hγ h)
  have hmat : (h.1 : Matrix (Fin n) (Fin n) K) * (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) =
      (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) *
        ((conjAutOfNormalizer hγ h).1 : Matrix (Fin n) (Fin n) K) := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; simp [conjAutOfNormalizer, mul_assoc]
  calc (h.1 : Matrix (Fin n) (Fin n) K) *ᵥ w
      = ((h.1 : Matrix (Fin n) (Fin n) K) * (↑γ⁻¹ : Matrix (Fin n) (Fin n) K)) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
    _ = ((↑γ⁻¹ : Matrix (Fin n) (Fin n) K) *
          ((conjAutOfNormalizer hγ h).1 : Matrix (Fin n) (Fin n) K)) *ᵥ v := by rw [hmat]
    _ = (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
          (((conjAutOfNormalizer hγ h).1 : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ ((χ (conjAutOfNormalizer hγ h) : K) • v) := by
          rw [hv_h]
    _ = (χ.comp (conjAutOfNormalizer hγ).toMonoidHom h : K) • w := by
          rw [Matrix.mulVec_smul]; rfl

private def cutoffSubgroup {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) (B : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {f : GL (Fin n) K | ∃ hf : f ∈ H, ∀ χ₁ χ₂ : H →* Kˣ,
    jointEigenspace H χ₁ ≠ ⊥ → jointEigenspace H χ₂ ≠ ⊥ →
    (Set.range (fun h : H ↦ χ₁ h / χ₂ h)).ncard ≤ B →
    χ₁ ⟨f, hf⟩ = χ₂ ⟨f, hf⟩}
  one_mem' := ⟨H.one_mem, fun χ₁ χ₂ _ _ _ ↦ by change χ₁ 1 = χ₂ 1; simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
    refine ⟨H.mul_mem ha hb, fun χ₁ χ₂ h₁ h₂ hbd ↦ ?_⟩
    have hmul : (⟨a * b, H.mul_mem ha hb⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [hmul, map_mul, map_mul, ha_eq χ₁ χ₂ h₁ h₂ hbd, hb_eq χ₁ χ₂ h₁ h₂ hbd]
  inv_mem' := by
    rintro a ⟨ha, ha_eq⟩
    refine ⟨H.inv_mem ha, fun χ₁ χ₂ h₁ h₂ hbd ↦ ?_⟩
    have hinv : (⟨a⁻¹, H.inv_mem ha⟩ : H) = (⟨a, ha⟩ : H)⁻¹ := rfl
    rw [hinv, map_inv, map_inv, ha_eq χ₁ χ₂ h₁ h₂ hbd]

private lemma cutoffSubgroup_le {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) (B : ℕ) : cutoffSubgroup H B ≤ H :=
  fun _ ⟨hf, _⟩ ↦ hf

private lemma normalizer_le_normalizer_cutoffSubgroup {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) (B : ℕ) :
    Subgroup.normalizer (H : Set (GL (Fin n) K)) ≤
      Subgroup.normalizer (cutoffSubgroup H B : Set (GL (Fin n) K)) := by
  have hconj_le : ∀ {γ : GL (Fin n) K},
      γ ∈ Subgroup.normalizer (H : Set (GL (Fin n) K)) →
      ∀ f ∈ cutoffSubgroup H B, γ * f * γ⁻¹ ∈ cutoffSubgroup H B := by
    intro γ hγ f ⟨hf, hf_eq⟩
    have hf' : γ * f * γ⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hγ _).mp hf
    refine ⟨hf', fun χ₁ χ₂ h₁ h₂ hbd ↦ ?_⟩
    let e := conjAutOfNormalizer hγ
    let χ₁' : H →* Kˣ := χ₁.comp e.toMonoidHom
    let χ₂' : H →* Kˣ := χ₂.comp e.toMonoidHom
    have hrange : Set.range (fun h : H ↦ χ₁' h / χ₂' h) =
        Set.range (fun h : H ↦ χ₁ h / χ₂ h) := by
      ext r; exact ⟨fun ⟨h, hr⟩ ↦ ⟨e h, hr⟩, fun ⟨h, hr⟩ ↦ ⟨e.symm h, by simp [χ₁', χ₂', ← hr]⟩⟩
    rw [← hrange] at hbd
    simpa [χ₁', χ₂', e, conjAutOfNormalizer] using
      hf_eq χ₁' χ₂' (jointEigenspace_conj_ne_bot hγ h₁) (jointEigenspace_conj_ne_bot hγ h₂) hbd
  intro γ hγ
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx ↦ hconj_le hγ x hx, fun hgx ↦ ?_⟩
  have h1 := hconj_le ((Subgroup.normalizer _).inv_mem hγ) (γ * x * γ⁻¹) hgx
  have heq : γ⁻¹ * (γ * x * γ⁻¹) * γ⁻¹⁻¹ = x := by group
  rwa [heq] at h1

private lemma jointEigenspace_eq_eigChar {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K)
    (d : H → Fin n → Kˣ) (hd : ∀ h : H, g * h.1 * g⁻¹ = glDiagonal (d h)) :
    let d_hom : Fin n → (H →* Kˣ) := fun i ↦
      { toFun := fun h ↦ d h i
        map_one' := congrFun (glDiagonal_injective (show glDiagonal (d 1) = glDiagonal 1 by
          rw [← hd 1, OneMemClass.coe_one, mul_one, mul_inv_cancel, glDiagonal_one])) i
        map_mul' := fun h₁ h₂ ↦ congrFun (glDiagonal_injective
          (show glDiagonal (d (h₁ * h₂)) = glDiagonal (d h₁ * d h₂) by
            rw [← hd (h₁ * h₂), ← glDiagonal_mul, ← hd h₁, ← hd h₂]
            change g * (h₁.1 * h₂.1) * g⁻¹ = (g * h₁.1 * g⁻¹) * (g * h₂.1 * g⁻¹)
            group)) i }
    (∀ i : Fin n, jointEigenspace H (d_hom i) ≠ ⊥) ∧
    (∀ χ : H →* Kˣ, jointEigenspace H χ ≠ ⊥ → ∃ i : Fin n, χ = d_hom i) ∧
    (∀ i j : Fin n, Set.range (fun h : H ↦ d_hom i h / d_hom j h) =
      ratioSet (conjSubgroup g H) i j) := by
  intro d_hom
  refine ⟨?_, ?_, ?_⟩
  · intro i hbot
    let v : Fin n → K := (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i (1 : K)
    have hv0 : v ≠ 0 := fun h0 ↦ by
      have hmul : (g : Matrix (Fin n) (Fin n) K) *ᵥ v = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec] at hmul
      have h1 : (Pi.single i (1 : K) : Fin n → K) i = 0 := congrFun hmul i
      simp at h1
    apply hv0; rw [Submodule.eq_bot_iff] at hbot
    refine hbot v (mem_jointEigenspace_iff.mpr fun h ↦ ?_)
    have hmat : (h.1 : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) =
        (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * Matrix.diagonal (fun k ↦ (d h k : K)) := by
      rw [← coe_glDiagonal, ← hd h, ← Units.val_mul, ← Units.val_mul]
      congr 1; change h.1 * g⁻¹ = g⁻¹ * (g * h.1 * g⁻¹); group
    have hdiag_v : Matrix.diagonal (fun k ↦ (d h k : K)) *ᵥ Pi.single i (1 : K) =
        (d h i : K) • Pi.single i (1 : K) := by
      ext k; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    calc (h.1 : Matrix (Fin n) (Fin n) K) *ᵥ v
        = ((h.1 : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) *ᵥ
            Pi.single i (1 : K) := by rw [Matrix.mulVec_mulVec]
      _ = ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) * Matrix.diagonal (fun k ↦ (d h k : K))) *ᵥ
            Pi.single i (1 : K) := by rw [hmat]
      _ = (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
            (Matrix.diagonal (fun k ↦ (d h k : K)) *ᵥ Pi.single i (1 : K)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ ((d h i : K) • Pi.single i (1 : K)) := by
          rw [hdiag_v]
      _ = (d_hom i h : K) • v := by rw [Matrix.mulVec_smul]; rfl
  · intro χ hne
    have hex : ∃ v : Fin n → K, v ∈ jointEigenspace H χ ∧ v ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; rw [Submodule.eq_bot_iff]; exact hall
    obtain ⟨v, hv, hv0⟩ := hex
    let w : Fin n → K := (g : Matrix (Fin n) (Fin n) K) *ᵥ v
    have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| by
      have hmul : (↑g⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ w = 0 := by rw [h0, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec] at hmul
    have hwi : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    obtain ⟨i, hwi0⟩ := hwi
    refine ⟨i, MonoidHom.ext fun h ↦ ?_⟩
    have hv_h := mem_jointEigenspace_iff.mp hv h
    have hconj : (glDiagonal (d h) : Matrix (Fin n) (Fin n) K) *ᵥ w = (χ h : K) • w := by
      calc (glDiagonal (d h) : Matrix (Fin n) (Fin n) K) *ᵥ w
          = ((↑(g * h.1 * g⁻¹) : Matrix (Fin n) (Fin n) K) *
              (g : Matrix (Fin n) (Fin n) K)) *ᵥ v := by rw [hd h, Matrix.mulVec_mulVec]
        _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ ((h.1 : Matrix (Fin n) (Fin n) K) *ᵥ v) := by
              have hmul : (↑(g * h.1 * g⁻¹) : Matrix (Fin n) (Fin n) K) *
                  (g : Matrix (Fin n) (Fin n) K) =
                  (g : Matrix (Fin n) (Fin n) K) * (h.1 : Matrix (Fin n) (Fin n) K) := by
                rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
              rw [hmul, ← Matrix.mulVec_mulVec]
        _ = (g : Matrix (Fin n) (Fin n) K) *ᵥ ((χ h : K) • v) := by rw [hv_h]
        _ = (χ h : K) • w := by rw [Matrix.mulVec_smul]
    have hi_eq := congrFun hconj i
    rw [coe_glDiagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
    exact Units.ext (mul_right_cancel₀ hwi0 hi_eq).symm
  · intro i j
    ext r
    simp only [Set.mem_range, mem_ratioSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl⟩
      exact ⟨d h, by rw [← hd h, mem_conjSubgroup_iff]; simp [mul_assoc, h.2], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hh : g⁻¹ * glDiagonal a * g ∈ H := by rwa [← mem_conjSubgroup_iff]
      have hd_eq : d ⟨g⁻¹ * glDiagonal a * g, hh⟩ = a := glDiagonal_injective (by
        rw [← hd ⟨g⁻¹ * glDiagonal a * g, hh⟩]; group)
      exact ⟨⟨g⁻¹ * glDiagonal a * g, hh⟩, by simp [d_hom, hd_eq]⟩

private lemma mem_cutoffSubgroup_iff_of_diagonal {n B : ℕ} {K : Type*} [Field K]
    {H : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K}
    {d : H → Fin n → Kˣ} (hd : ∀ h : H, g * h.1 * g⁻¹ = glDiagonal (d h))
    {f : GL (Fin n) K} (hf : f ∈ H) :
    f ∈ cutoffSubgroup H B ↔
      ∀ i j : Fin n, (ratioSet (conjSubgroup g H) i j).ncard ≤ B →
        d ⟨f, hf⟩ i = d ⟨f, hf⟩ j := by
  obtain ⟨h1, h2, h3⟩ := jointEigenspace_eq_eigChar H g d hd
  refine ⟨fun hfcut i j hbd ↦ ?_, fun hdiag ↦ ⟨hf, fun χ₁ χ₂ h₁ h₂ hbd ↦ ?_⟩⟩
  · obtain ⟨_, hf_eq⟩ := hfcut
    rw [← h3 i j] at hbd
    exact hf_eq _ _ (h1 i) (h1 j) hbd
  · obtain ⟨i, rfl⟩ := h2 χ₁ h₁; obtain ⟨j, rfl⟩ := h2 χ₂ h₂
    rw [h3 i j] at hbd
    exact hdiag i j hbd

private lemma cutoffSubgroup_relIndex_le {n B : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) [Finite H] (hB1 : 1 ≤ B) (g : GL (Fin n) K)
    (d : H → Fin n → Kˣ) (hd : ∀ h : H, g * h.1 * g⁻¹ = glDiagonal (d h)) :
    (cutoffSubgroup H B).relIndex H ≤ B ^ (n * n) := by
  classical
  let P_le := {p : Fin n × Fin n // (ratioSet (conjSubgroup g H) p.1 p.2).ncard ≤ B}
  let _ : Fintype P_le := Fintype.ofFinite P_le
  let Φ : H →* ((p : P_le) → Kˣ) :=
    { toFun := fun h p ↦ d h p.1.1 / d h p.1.2
      map_one' := by
        ext p
        have h1 : d 1 = 1 := glDiagonal_injective (by
          rw [← hd 1, OneMemClass.coe_one, mul_one, mul_inv_cancel, glDiagonal_one])
        simp [h1]
      map_mul' := fun h₁ h₂ ↦ by
        ext p
        have hm : d (h₁ * h₂) = d h₁ * d h₂ := glDiagonal_injective (by
          rw [← hd (h₁ * h₂), ← glDiagonal_mul, ← hd h₁, ← hd h₂]
          change g * (h₁.1 * h₂.1) * g⁻¹ = (g * h₁.1 * g⁻¹) * (g * h₂.1 * g⁻¹)
          group)
        simp [hm, mul_div_mul_comm] }
  have hker_eq : (cutoffSubgroup H B).subgroupOf H = Φ.ker := by
    ext ⟨f, hf⟩
    rw [Subgroup.mem_subgroupOf, mem_cutoffSubgroup_iff_of_diagonal hd hf,
      MonoidHom.mem_ker, funext_iff]
    refine ⟨fun h p ↦ ?_, fun h i j hij ↦ div_eq_one.mp (h ⟨(i, j), hij⟩)⟩
    change d ⟨f, hf⟩ p.1.1 / d ⟨f, hf⟩ p.1.2 = 1
    rw [div_eq_one]; exact h p.1.1 p.1.2 p.2
  change ((cutoffSubgroup H B).subgroupOf H).index ≤ B ^ (n * n)
  rw [hker_eq, Subgroup.index_ker]
  have hconj_fin : Finite (conjSubgroup g H) :=
    Finite.of_equiv H
      (H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv
  have hR_fin : ∀ p : P_le, Finite (ratioSet (conjSubgroup g H) p.1.1 p.1.2) := fun p ↦
    (ratioSet_finite (conjSubgroup g H) p.1.1 p.1.2).to_subtype
  let ι : ↥Φ.range → ((p : P_le) → ↥(ratioSet (conjSubgroup g H) p.1.1 p.1.2)) :=
    fun y p ↦ ⟨y.1 p, by
      obtain ⟨h, hh⟩ := y.2; rw [← hh]
      exact ⟨d h, by rw [← hd h, mem_conjSubgroup_iff]; simp [mul_assoc, h.2], rfl⟩⟩
  have hι_inj : Function.Injective ι := fun y₁ y₂ heq ↦
    Subtype.ext (funext fun p ↦ congrArg Subtype.val (congrFun heq p))
  have hcard_le : Fintype.card P_le ≤ n * n :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod])
  calc Nat.card ↥Φ.range
      ≤ Nat.card ((p : P_le) → ↥(ratioSet (conjSubgroup g H) p.1.1 p.1.2)) :=
          Nat.card_le_card_of_injective ι hι_inj
    _ = ∏ p : P_le, Nat.card ↥(ratioSet (conjSubgroup g H) p.1.1 p.1.2) := Nat.card_pi
    _ = ∏ p : P_le, (ratioSet (conjSubgroup g H) p.1.1 p.1.2).ncard :=
          Finset.prod_congr rfl fun p _ ↦ Nat.card_coe_set_eq _
    _ ≤ ∏ _ : P_le, B := Finset.prod_le_prod (fun p _ ↦ p.2)
    _ = B ^ Fintype.card P_le := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ B ^ (n * n) := Nat.pow_le_pow_right hB1 hcard_le

private lemma ratioSet_ncard_le_relIndex_mul {n : ℕ} {K : Type*} [Field K]
    {F ℱ : Subgroup (GL (Fin n) K)} [Finite ℱ] (hFℱ : F ≤ ℱ) (g : GL (Fin n) K)
    (d : ℱ → Fin n → Kˣ) (hd : ∀ h : ℱ, g * h.1 * g⁻¹ = glDiagonal (d h)) (i j : Fin n) :
    (ratioSet (conjSubgroup g ℱ) i j).ncard ≤
      (ratioSet (conjSubgroup g F) i j).ncard * F.relIndex ℱ := by
  let φ : ℱ →* Kˣ :=
    { toFun := fun h ↦ d h i / d h j
      map_one' := by
        have h1 : d 1 = 1 := glDiagonal_injective (by
          rw [← hd 1, OneMemClass.coe_one, mul_one, mul_inv_cancel, glDiagonal_one])
        simp [h1]
      map_mul' := fun h₁ h₂ ↦ by
        have hm : d (h₁ * h₂) = d h₁ * d h₂ := glDiagonal_injective (by
          rw [← hd (h₁ * h₂), ← glDiagonal_mul, ← hd h₁, ← hd h₂]
          change g * (h₁.1 * h₂.1) * g⁻¹ = (g * h₁.1 * g⁻¹) * (g * h₂.1 * g⁻¹)
          group)
        simp [hm, mul_div_mul_comm] }
  let F₀ : Subgroup ℱ := F.subgroupOf ℱ
  have hrange_eq : (φ.range : Set Kˣ) = ratioSet (conjSubgroup g ℱ) i j := by
    ext r
    simp only [SetLike.mem_coe, MonoidHom.mem_range, mem_ratioSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl⟩
      exact ⟨d h, by rw [← hd h, mem_conjSubgroup_iff]; simp [mul_assoc, h.2], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hh : g⁻¹ * glDiagonal a * g ∈ ℱ := by rwa [← mem_conjSubgroup_iff]
      have ha_eq : d ⟨g⁻¹ * glDiagonal a * g, hh⟩ = a := glDiagonal_injective (by
        rw [← hd ⟨g⁻¹ * glDiagonal a * g, hh⟩]; group)
      exact ⟨⟨g⁻¹ * glDiagonal a * g, hh⟩, by simp [φ, ha_eq]⟩
  have hmap_eq : (Subgroup.map φ F₀ : Set Kˣ) = ratioSet (conjSubgroup g F) i j := by
    ext r
    simp only [SetLike.mem_coe, Subgroup.mem_map, mem_ratioSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, hhF, rfl⟩
      have hhF' : h.1 ∈ F := hhF
      exact ⟨d h, by rw [← hd h, mem_conjSubgroup_iff]; simp [mul_assoc, hhF'], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hhF : g⁻¹ * glDiagonal a * g ∈ F := by rwa [← mem_conjSubgroup_iff]
      have ha_eq : d ⟨g⁻¹ * glDiagonal a * g, hFℱ hhF⟩ = a := glDiagonal_injective (by
        rw [← hd ⟨g⁻¹ * glDiagonal a * g, hFℱ hhF⟩]; group)
      exact ⟨⟨g⁻¹ * glDiagonal a * g, hFℱ hhF⟩, hhF, by simp [φ, ha_eq]⟩
  have hcard_ℱ : (ratioSet (conjSubgroup g ℱ) i j).ncard = φ.ker.index := by
    rw [← hrange_eq, ← Nat.card_coe_set_eq]
    exact (Subgroup.index_ker φ).symm
  have hcard_F : (ratioSet (conjSubgroup g F) i j).ncard = φ.ker.relIndex F₀ := by
    rw [← hmap_eq, ← Nat.card_coe_set_eq]
    exact (Subgroup.relIndex_ker F₀ φ).symm
  have hpos_inf : 0 < (F₀ ⊓ φ.ker).index := by
    have hmul := Subgroup.index_mul_card (F₀ ⊓ φ.ker)
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hmul
      exact Nat.card_pos.ne' hmul.symm
  rw [hcard_ℱ, hcard_F]
  calc φ.ker.index
      ≤ (F₀ ⊓ φ.ker).index := Nat.le_of_dvd hpos_inf (Subgroup.index_dvd_of_le inf_le_right)
    _ = (F₀ ⊓ φ.ker).relIndex F₀ * F₀.index := (Subgroup.relIndex_mul_index inf_le_left).symm
    _ = (φ.ker ⊓ F₀).relIndex F₀ * F₀.index := by rw [inf_comm]
    _ = φ.ker.relIndex F₀ * F.relIndex ℱ := by rw [Subgroup.inf_relIndex_right]; rfl

private lemma le_unique_maximal_of_isMFan {n M₀ : ℕ} {K : Type*} [Field K]
    {G ℱ H : Subgroup (GL (Fin n) K)} [Finite G]
    (huniq : ∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M₀ G F' → F' = ℱ)
    (hHG : H ≤ G) (hMH : IsMFan M₀ H) : H ≤ ℱ := by
  classical
  have hSub_fin : Finite (Subgroup G) :=
    Finite.of_injective (fun A : Subgroup G ↦ (A : Set G)) SetLike.coe_injective
  let S₀ : Set (Subgroup G) := {A : Subgroup G | H.subgroupOf G ≤ A ∧ IsMFan M₀ (A.map G.subtype)}
  have hS₀_fin : S₀.Finite := Set.toFinite S₀
  let T : Finset (Subgroup G) := hS₀_fin.toFinset
  have hH_mem : H.subgroupOf G ∈ T := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨le_rfl, by simpa [Subgroup.map_subgroupOf_eq_of_le hHG] using hMH⟩
  obtain ⟨A_max, hA_mem, hA_max⟩ := Finset.exists_max_image T (fun A ↦ Nat.card A) ⟨_, hH_mem⟩
  have hA_prop : H.subgroupOf G ≤ A_max ∧ IsMFan M₀ (A_max.map G.subtype) :=
    (Set.Finite.mem_toFinset hS₀_fin).mp hA_mem
  let F_max : Subgroup (GL (Fin n) K) := A_max.map G.subtype
  have hHF : H ≤ F_max := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hHG]
    exact Subgroup.map_mono hA_prop.1
  have hmax : IsMaximalMFan M₀ G F_max := by
    refine ⟨Subgroup.map_subtype_le A_max, hA_prop.2, fun F' hF'G hMF' hFF' ↦ ?_⟩
    let A' : Subgroup G := F'.subgroupOf G
    have hA_le : A_max ≤ A' := fun ⟨x, hxG⟩ hxA ↦ hFF' ⟨⟨x, hxG⟩, hxA, rfl⟩
    have hA'_mem : A' ∈ T := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hA_prop.1.trans hA_le, by simpa [A', Subgroup.map_subgroupOf_eq_of_le hF'G] using hMF'⟩
    have hA_eq : A_max = A' := Subgroup.eq_of_le_of_card_ge hA_le (hA_max A' hA'_mem)
    calc F_max = A'.map G.subtype := by rw [← hA_eq]
      _ = F' := Subgroup.map_subgroupOf_eq_of_le hF'G
  rw [← huniq F_max hmax]
  exact hHF

private lemma exists_glDiagonal_of_offDiag_zero {n : ℕ} {K : Type*} [Field K]
    (M : GL (Fin n) K) (hoff : ∀ i j : Fin n, i ≠ j → (M : Matrix (Fin n) (Fin n) K) i j = 0) :
    ∃ a : Fin n → Kˣ, M = glDiagonal a := by
  have hmat : (M : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun i ↦ (M : Matrix (Fin n) (Fin n) K) i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hoff i j hij]
  have hdet : (Matrix.diagonal (fun i ↦ (M : Matrix (Fin n) (Fin n) K) i i)).det ≠ 0 := by
    rw [← hmat]
    exact (Matrix.GeneralLinearGroup.det M).ne_zero
  rw [Matrix.det_diagonal] at hdet
  refine ⟨fun i ↦ Units.mk0 ((M : Matrix (Fin n) (Fin n) K) i i)
    (fun h0 ↦ hdet (Finset.prod_eq_zero (Finset.mem_univ i) h0)), Units.ext ?_⟩
  simpa [coe_glDiagonal] using hmat

private lemma eventually_ncard_ratioSet_ge_of_infinite {n N : ℕ} {K : ℕ → Type*}
    [∀ m, Field (K m)] {G : ∀ m, Subgroup (GL (Fin n) (K m))} [∀ m, Finite (G m)]
    {F' : Subgroup (GL (Fin n) (UltraproductField K))}
    {H_seq : ∀ m, Subgroup (GL (Fin n) (K m))}
    (hF'_le : F' ≤ InternalSubgroup H_seq)
    (hH_le : ∀ᶠ m in NonstandardFilter, H_seq m ≤ G m)
    (P_seq : ∀ m, GL (Fin n) (K m))
    (P' : GL (Fin n) (UltraproductField K))
    (hP_seq : (glUltraproductEquiv n K).symm
      (P_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) = P')
    (d' : GL (Fin n) (UltraproductField K) → Fin n → UltraproductField K)
    (hdiag' : ∀ f ∈ F', (↑(P'⁻¹ * f * P') : Matrix (Fin n) (Fin n) (UltraproductField K)) =
      Matrix.diagonal (d' f))
    (hdiag_ev : ∀ᶠ m in NonstandardFilter,
      ∀ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a)
    {i j : Fin n}
    (hinf : ({x : UltraproductField K | ∃ f ∈ F', d' f i / d' f j = x}).Infinite) :
    ∀ᶠ m in NonstandardFilter,
      N ≤ (ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) i j).ncard := by
  classical
  obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq N
  let e : Fin N ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
  have hex_f : ∀ k : Fin N, ∃ f ∈ F', d' f i / d' f j = (e k).1 := fun k ↦ ht_sub (e k).2
  choose f_hat hf_hat_mem hf_hat_eq using hex_f
  have hex_seq : ∀ k : Fin N, ∃ f_seq : ∀ m, GL (Fin n) (K m),
      (∀ᶠ m in NonstandardFilter, f_seq m ∈ H_seq m) ∧
      (glUltraproductEquiv n K).symm
        (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) = f_hat k :=
    fun k ↦ mem_internalSubgroup_iff.mp (hF'_le (hf_hat_mem k))
  choose f_seq hf_seq_ev hf_seq_eq using hex_seq
  let c_seq : Fin N → ∀ m, K m := fun k m ↦
    ((↑((P_seq m)⁻¹ * f_seq k m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) i i) /
    ((↑((P_seq m)⁻¹ * f_seq k m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) j j)
  have hd_entry : ∀ (u_seq : ∀ m, GL (Fin n) (K m)),
      (glUltraproductEquiv n K).symm
        (u_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) ∈ F' →
      ∀ r : Fin n,
        d' ((glUltraproductEquiv n K).symm
          (u_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) r =
        ((fun m ↦ ((↑((P_seq m)⁻¹ * u_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) r r) :
          ∀ m, K m) : UltraproductField K) := by
    intro u_seq hu_mem r
    have hmat_eq : P'⁻¹ * (glUltraproductEquiv n K).symm
        (u_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) * P' =
        (glUltraproductEquiv n K).symm
          ((fun m ↦ (P_seq m)⁻¹ * u_seq m * P_seq m : ∀ m, GL (Fin n) (K m)) :
            NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
      rw [← hP_seq, ← map_inv, ← map_mul, ← map_mul]; rfl
    have hdiag_rr := congrFun (congrFun (hdiag' _ hu_mem) r) r
    rw [Matrix.diagonal_apply_eq] at hdiag_rr
    rw [← hdiag_rr, hmat_eq, glUltraproductEquiv_symm_coe_apply]
  have hc_eq : ∀ k : Fin N, (e k).1 =
      ((fun m ↦ c_seq k m : ∀ m, K m) : UltraproductField K) := fun k ↦ by
    rw [← hf_hat_eq k, ← hf_seq_eq k]
    have hf_mem' : (glUltraproductEquiv n K).symm
        (f_seq k : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) ∈ F' := by
      rw [hf_seq_eq k]; exact hf_hat_mem k
    rw [hd_entry (f_seq k) hf_mem' i, hd_entry (f_seq k) hf_mem' j, ← Filter.Product.coe_div]
    rfl
  have hc_ne_ev : ∀ q : Fin N × Fin N, ∀ᶠ m in NonstandardFilter,
      q.1 ≠ q.2 → c_seq q.1 m ≠ c_seq q.2 m := by
    intro q
    by_cases hq : q.1 = q.2
    · exact Eventually.of_forall fun _ h ↦ absurd hq h
    · have hne_hat : ((fun m ↦ c_seq q.1 m : ∀ m, K m) : UltraproductField K) ≠
          ((fun m ↦ c_seq q.2 m : ∀ m, K m) : UltraproductField K) := by
        rw [← hc_eq q.1, ← hc_eq q.2]
        exact fun heq ↦ hq (e.injective (Subtype.ext heq))
      rw [ne_eq, Filter.Product.coe_eq, ← Ultrafilter.eventually_not] at hne_hat
      exact hne_hat.mono fun _ hm _ ↦ hm
  filter_upwards [hH_le, hdiag_ev, Filter.eventually_all.mpr hf_seq_ev,
    Filter.eventually_all.mpr hc_ne_ev] with m hmH hmd hmf hmc
  let R := ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) i j
  have hconj_fin : Finite (conjSubgroup (P_seq m)⁻¹ (H_seq m)) := by
    have hHm_fin : Finite (H_seq m) :=
      Finite.of_injective (Subgroup.inclusion hmH) (Subgroup.inclusion_injective _)
    exact Finite.of_equiv (H_seq m)
      ((H_seq m).equivMapOfInjective (MulAut.conj (P_seq m)⁻¹).toMonoidHom
        (MulAut.conj (P_seq m)⁻¹).injective).toEquiv
  have hR_fin : R.Finite := ratioSet_finite _ _ _
  have hmaps : ∀ k : Fin N, c_seq k m ∈ (Units.val '' R) := fun k ↦ by
    have hcm : (P_seq m)⁻¹ * f_seq k m * P_seq m ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m) := by
      rw [mem_conjSubgroup_iff, inv_inv]
      simpa [mul_assoc] using hmf k
    obtain ⟨a, ha⟩ := hmd _ hcm
    refine ⟨a i / a j, ⟨a, ha ▸ hcm, rfl⟩, ?_⟩
    rw [Units.val_div_eq_div_val]
    simp only [c_seq, ha, coe_glDiagonal, Matrix.diagonal_apply_eq]
  have hinj : Function.Injective (fun k : Fin N ↦ (⟨c_seq k m, hmaps k⟩ : ↥(Units.val '' R))) :=
    fun k₁ k₂ heq ↦ by
      by_contra hne
      exact hmc (k₁, k₂) hne (congrArg Subtype.val heq)
  have hcard_im : Nat.card ↥(Units.val '' R) = R.ncard := by
    rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective R (fun _ _ ↦ Units.ext)]
  let _ : Finite ↥(Units.val '' R) := (hR_fin.image Units.val).to_subtype
  calc N = Nat.card (Fin N) := (Nat.card_fin N).symm
    _ ≤ Nat.card ↥(Units.val '' R) := Nat.card_le_card_of_injective _ hinj
    _ = R.ncard := hcard_im

private lemma eventually_isMFan_of_isNonstandardFan {n M : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {G : ∀ m, Subgroup (GL (Fin n) (K m))} [∀ m, Finite (G m)]
    {F' : Subgroup (GL (Fin n) (UltraproductField K))}
    (hF' : IsNonstandardFan G F')
    {H_seq : ∀ m, Subgroup (GL (Fin n) (K m))}
    (hF'_eq : F' = InternalSubgroup H_seq)
    (hH_le : ∀ᶠ m in NonstandardFilter, H_seq m ≤ G m)
    (hM2 : 2 ≤ M) :
    ∀ᶠ m in NonstandardFilter, IsMFan M (H_seq m) := by
  classical
  rw [isNonstandardFan_def] at hF'
  obtain ⟨_, P', d', hdiag', hrat'⟩ := hF'
  obtain ⟨P_seq, hP_seq⟩ := exists_seq_eq_glUltraproductEquiv_symm P'
  have hdiag_ev : ∀ᶠ m in NonstandardFilter,
      ∀ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a := by
    by_contra hnot
    rw [← Ultrafilter.eventually_not] at hnot
    have hbad : ∀ m, ∃ h : GL (Fin n) (K m),
        (∃ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m),
          ∀ a : Fin n → (K m)ˣ, f ≠ glDiagonal a) →
        h ∈ H_seq m ∧ ∃ i j : Fin n, i ≠ j ∧
          ((↑((P_seq m)⁻¹ * h * P_seq m) : Matrix (Fin n) (Fin n) (K m)) i j) ≠ 0 := by
      intro m
      by_cases hm : ∃ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m),
          ∀ a : Fin n → (K m)ˣ, f ≠ glDiagonal a
      · obtain ⟨f, hf, hnotdiag⟩ := hm
        have hfH : P_seq m * f * (P_seq m)⁻¹ ∈ H_seq m := by
          rw [mem_conjSubgroup_iff, inv_inv] at hf; simpa [mul_assoc] using hf
        have hconj : (P_seq m)⁻¹ * (P_seq m * f * (P_seq m)⁻¹) * P_seq m = f := by group
        have hoff : ∃ i j : Fin n, i ≠ j ∧ (f : Matrix (Fin n) (Fin n) (K m)) i j ≠ 0 := by
          by_contra hall; push Not at hall
          obtain ⟨a, ha⟩ := exists_glDiagonal_of_offDiag_zero f hall
          exact hnotdiag a ha
        exact ⟨P_seq m * f * (P_seq m)⁻¹, fun _ ↦ ⟨hfH, by rwa [hconj]⟩⟩
      · exact ⟨1, fun h ↦ absurd h hm⟩
    choose h_seq hh_seq using hbad
    have hbad_ev : ∀ᶠ m in NonstandardFilter,
        h_seq m ∈ H_seq m ∧ ∃ i j : Fin n, i ≠ j ∧
          ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) i j) ≠ 0 :=
      hnot.mono fun m hm ↦ by push Not at hm; exact hh_seq m hm
    let h_hat : GL (Fin n) (UltraproductField K) :=
      (glUltraproductEquiv n K).symm (h_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
    have hh_hat : h_hat ∈ F' := by
      rw [hF'_eq]; exact mem_internalSubgroup_iff.mpr ⟨h_seq, hbad_ev.mono fun _ h ↦ h.1, rfl⟩
    have hmat_eq : P'⁻¹ * h_hat * P' =
        (glUltraproductEquiv n K).symm
          ((fun m ↦ (P_seq m)⁻¹ * h_seq m * P_seq m : ∀ m, GL (Fin n) (K m)) :
            NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
      dsimp only [h_hat]; rw [← hP_seq, ← map_inv, ← map_mul, ← map_mul]; rfl
    have hoff_zero : ∀ p : Fin n × Fin n, ∀ᶠ m in NonstandardFilter,
        p.1 ≠ p.2 →
          ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.1 p.2) = 0 := by
      intro p
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h ↦ absurd hp h
      · have h0 := congrFun (congrFun (hdiag' h_hat hh_hat) p.1) p.2
        rw [Matrix.diagonal_apply_ne _ hp, hmat_eq, glUltraproductEquiv_symm_coe_apply,
          ← Filter.Product.coe_zero, Filter.Product.coe_eq] at h0
        exact h0.mono fun _ hm _ ↦ hm
    obtain ⟨m, ⟨_, i, j, hij, hne⟩, hall⟩ :=
      (hbad_ev.and (Filter.eventually_all.mpr hoff_zero)).exists
    exact hne (hall (i, j) hij)
  have hrat_ev : ∀ p : Fin n × Fin n, ∀ᶠ m in NonstandardFilter,
      ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) p.1 p.2 = {1} ∨
        M ≤ (ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) p.1 p.2).ncard := by
    intro p
    rcases hrat' p with hsing | hinf
    · by_contra hnot
      rw [← Ultrafilter.eventually_not] at hnot
      have hbad : ∀ m, ∃ h : GL (Fin n) (K m),
          (ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) p.1 p.2 ≠ {1} ∧
            ∀ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a) →
          h ∈ H_seq m ∧
            ((↑((P_seq m)⁻¹ * h * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.1 p.1) ≠
            ((↑((P_seq m)⁻¹ * h * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.2 p.2) := by
        intro m
        by_cases hm : ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) p.1 p.2 ≠ {1} ∧
            ∀ f ∈ conjSubgroup (P_seq m)⁻¹ (H_seq m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a
        · have hex : ∃ r ∈ ratioSet (conjSubgroup (P_seq m)⁻¹ (H_seq m)) p.1 p.2, r ≠ 1 := by
            by_contra hall; push Not at hall; apply hm.1; ext r
            exact ⟨fun hr ↦ Set.mem_singleton_iff.mpr (hall r hr),
              fun hr ↦ Set.mem_singleton_iff.mp hr ▸ one_mem_ratioSet _ _ _⟩
          obtain ⟨r, ⟨a, ha_mem, rfl⟩, ha_ne⟩ := hex
          have hh_mem : P_seq m * glDiagonal a * (P_seq m)⁻¹ ∈ H_seq m := by
            rw [mem_conjSubgroup_iff, inv_inv] at ha_mem; simpa [mul_assoc] using ha_mem
          have hconj : (P_seq m)⁻¹ * (P_seq m * glDiagonal a * (P_seq m)⁻¹) * P_seq m =
              glDiagonal a := by group
          refine ⟨P_seq m * glDiagonal a * (P_seq m)⁻¹, fun _ ↦ ⟨hh_mem, ?_⟩⟩
          rw [hconj, coe_glDiagonal]; simp only [Matrix.diagonal_apply_eq]
          intro heq; exact ha_ne (div_eq_one.mpr (Units.ext heq))
        · exact ⟨1, fun h ↦ absurd h hm⟩
      choose h_seq hh_seq using hbad
      have hbad_ev : ∀ᶠ m in NonstandardFilter,
          h_seq m ∈ H_seq m ∧
            ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.1 p.1) ≠
            ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.2 p.2) :=
        (hnot.and hdiag_ev).mono fun m ⟨hm1, hm2⟩ ↦ hh_seq m ⟨fun hs ↦ hm1 (Or.inl hs), hm2⟩
      let h_hat : GL (Fin n) (UltraproductField K) := (glUltraproductEquiv n K).symm
        (h_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
      have hh_hat : h_hat ∈ F' := by
        rw [hF'_eq]; exact mem_internalSubgroup_iff.mpr ⟨h_seq, hbad_ev.mono fun _ h ↦ h.1, rfl⟩
      have hd1_one : d' 1 p.1 / d' 1 p.2 = 1 := by
        have h1_diag := hdiag' 1 F'.one_mem
        have h1_1 : d' 1 p.1 = 1 := by simpa using (congrFun (congrFun h1_diag p.1) p.1).symm
        have h1_2 : d' 1 p.2 = 1 := by simpa using (congrFun (congrFun h1_diag p.2) p.2).symm
        rw [h1_1, h1_2, div_one]
      have hratio_eq := hsing
        (show d' h_hat p.1 / d' h_hat p.2 ∈ _ from ⟨h_hat, hh_hat, rfl⟩)
        (show (1 : UltraproductField K) ∈ _ from ⟨1, F'.one_mem, hd1_one⟩)
      have hd_ne : d' h_hat p.2 ≠ 0 := by
        have hdet : (Matrix.diagonal (d' h_hat)).det ≠ 0 := by
          rw [← hdiag' h_hat hh_hat]
          exact (Matrix.GeneralLinearGroup.det (P'⁻¹ * h_hat * P')).ne_zero
        rw [Matrix.det_diagonal] at hdet
        exact fun h0 ↦ hdet (Finset.prod_eq_zero (Finset.mem_univ p.2) h0)
      have hd_eq : d' h_hat p.1 = d' h_hat p.2 := (div_eq_one_iff_eq hd_ne).mp hratio_eq
      have hmat_eq : P'⁻¹ * h_hat * P' =
          (glUltraproductEquiv n K).symm
            ((fun m ↦ (P_seq m)⁻¹ * h_seq m * P_seq m : ∀ m, GL (Fin n) (K m)) :
              NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
        dsimp only [h_hat]; rw [← hP_seq, ← map_inv, ← map_mul, ← map_mul]; rfl
      have hd_p1 : d' h_hat p.1 = ((fun m ↦
          ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.1 p.1) :
          ∀ m, K m) : UltraproductField K) := by
        have h := congrFun (congrFun (hdiag' h_hat hh_hat) p.1) p.1
        rw [Matrix.diagonal_apply_eq] at h
        rw [← h, hmat_eq, glUltraproductEquiv_symm_coe_apply]
      have hd_p2 : d' h_hat p.2 = ((fun m ↦
          ((↑((P_seq m)⁻¹ * h_seq m * P_seq m) : Matrix (Fin n) (Fin n) (K m)) p.2 p.2) :
          ∀ m, K m) : UltraproductField K) := by
        have h := congrFun (congrFun (hdiag' h_hat hh_hat) p.2) p.2
        rw [Matrix.diagonal_apply_eq] at h
        rw [← h, hmat_eq, glUltraproductEquiv_symm_coe_apply]
      rw [hd_p1, hd_p2, Filter.Product.coe_eq] at hd_eq
      obtain ⟨m, heq, _, hne⟩ := (hd_eq.and hbad_ev).exists
      exact hne heq
    · exact (eventually_ncard_ratioSet_ge_of_infinite (le_of_eq hF'_eq) hH_le P_seq P' hP_seq d'
        hdiag' hdiag_ev hinf).mono fun _ hm ↦ Or.inr hm
  filter_upwards [hdiag_ev, Filter.eventually_all.mpr hrat_ev] with m hmd hmr
  exact ⟨hM2, (P_seq m)⁻¹, hmd, fun i j ↦ hmr (i, j)⟩

private lemma exists_perm_eq_diag_of_conj_diag {n : ℕ} {L : Type*} [Field L]
    {F : Subgroup (GL (Fin n) L)} {P₁ P₂ : GL (Fin n) L}
    {d₁ d₂ : GL (Fin n) L → Fin n → L}
    (h1 : ∀ f ∈ F, (↑(P₁⁻¹ * f * P₁) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (d₁ f))
    (h2 : ∀ f ∈ F, (↑(P₂⁻¹ * f * P₂) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (d₂ f)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, ∀ f ∈ F, d₁ f i = d₂ f (τ i) := by
  let Q : Matrix (Fin n) (Fin n) L := (↑(P₁⁻¹ * P₂) : Matrix (Fin n) (Fin n) L)
  have hQ_det : Q.det ≠ 0 := (Matrix.GeneralLinearGroup.det (P₁⁻¹ * P₂)).ne_zero
  rw [Matrix.det_apply] at hQ_det
  have hex_σ : ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, Q (σ i) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ_det (Finset.sum_eq_zero fun σ _ ↦ hall σ)
  obtain ⟨σ, hσ⟩ := hex_σ
  have hQ_nz : ∀ i : Fin n, Q (σ i) i ≠ 0 := fun i hi ↦ hσ <| by
    rw [Finset.prod_eq_zero (f := fun j ↦ Q (σ j) j) (Finset.mem_univ i) hi, smul_zero]
  let τ : Equiv.Perm (Fin n) := σ⁻¹
  refine ⟨τ, fun i f hf ↦ ?_⟩
  have hcomm : (↑(P₁⁻¹ * f * P₁) : Matrix (Fin n) (Fin n) L) * Q =
      Q * (↑(P₂⁻¹ * f * P₂) : Matrix (Fin n) (Fin n) L) := by
    dsimp only [Q]; rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  rw [h1 f hf, h2 f hf] at hcomm
  have hij := congrFun (congrFun hcomm i) (τ i)
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Q i (τ i)) (d₂ f (τ i))] at hij
  have hq : Q i (τ i) ≠ 0 := by
    have hσ_eq := hQ_nz (τ i)
    rwa [show σ (τ i) = i from Equiv.apply_symm_apply σ i] at hσ_eq
  exact mul_right_cancel₀ hq hij

end CutoffAndComparison

/-! ### 3. Jordan's Original Formulation and Algebraically Closed Specialization -/

section OriginalFormulation

/-- Jordan's original non-standard formulation (`arXiv:2305.00722`, Section 6):
for any dimension `n : ℕ` and any sequence of finite subgroups `G m ≤ GL (Fin n) (K m)` of
diagonalizable elements, there exists a sequence of subgroups `F_seq m ≤ G m` whose internal
ultraproduct `InternalSubgroup F_seq` is the unique maximal nonstandard fan in `InternalSubgroup G`,
contains `InternalSubgroup (fun m ↦ scalarSubgroup (G m))`, is normal in `InternalSubgroup G`,
and has limited hyperreal index `([G m : F_seq m])^*`. -/
theorem jordan_original_formulation.{u} {n : ℕ} (K : ℕ → Type u) [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) [∀ m, Finite (G m)]
    (hdiag : ∀ m, ∀ g ∈ G m, (g : Matrix (Fin n) (Fin n) (K m)).IsDiagonalizable) :
    ∃ F_seq : ∀ m, Subgroup (GL (Fin n) (K m)),
      (∀ m, F_seq m ≤ G m) ∧
      IsNonstandardFan G (InternalSubgroup F_seq) ∧
      InternalSubgroup (fun m ↦ scalarSubgroup (G m)) ≤ InternalSubgroup F_seq ∧
      (∀ F' : Subgroup (GL (Fin n) (UltraproductField K)),
        IsNonstandardFan G F' → F' ≤ InternalSubgroup F_seq) ∧
      (∀ g ∈ InternalSubgroup G, ∀ f ∈ InternalSubgroup F_seq,
        g * f * g⁻¹ ∈ InternalSubgroup F_seq) ∧
      IsLimitedHyperreal (Hyperreal.ofSeq fun m ↦ ((F_seq m).relIndex (G m) : ℝ)) := by
  classical
  obtain ⟨M₀, N₀, hM₀2, _, hJ⟩ := jordanIndHyp_nonstandard.{u} n
  have hpick : ∀ m, ∃ ℱ : Subgroup (GL (Fin n) (K m)),
      IsMaximalMFan M₀ (G m) ℱ ∧
      (∀ F' : Subgroup (GL (Fin n) (K m)), IsMaximalMFan M₀ (G m) F' → F' = ℱ) ∧
      ℱ.relIndex (G m) ≤ N₀ := fun m ↦ hJ (K m) (G m) (hdiag m)
  choose ℱ hmax huniq hℱ_idx using hpick
  have hdiag_pick : ∀ m, ∃ g : GL (Fin n) (K m),
      (∀ f ∈ conjSubgroup g (ℱ m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a) ∧
      ∀ i j : Fin n, ratioSet (conjSubgroup g (ℱ m)) i j = {1} ∨
        M₀ ≤ (ratioSet (conjSubgroup g (ℱ m)) i j).ncard := fun m ↦ by
    have hm := (hmax m).2.1; rw [isMFan_def] at hm; exact hm.2
  choose g_seq hg_diag _ using hdiag_pick
  have hd_ℱ_ex : ∀ m (h : ℱ m), ∃ a : Fin n → (K m)ˣ,
      g_seq m * h.1 * (g_seq m)⁻¹ = glDiagonal a := fun m h ↦
    hg_diag m _ (by rw [mem_conjSubgroup_iff]; simp [mul_assoc, h.2])
  choose d_ℱ hd_ℱ using hd_ℱ_ex
  let r_card : Fin n × Fin n → ℕ → ℕ := fun p m ↦
    (ratioSet (conjSubgroup (g_seq m) (ℱ m)) p.1 p.2).ncard
  let P_lim : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ IsLimitedHyperreal (Hyperreal.ofSeq fun m ↦ (r_card p m : ℝ))
  let P_unlim : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ IsUnlimitedHyperreal (Hyperreal.ofSeq fun m ↦ (r_card p m : ℝ))
  have hb_ex : ∀ p : Fin n × Fin n, ∃ b : ℕ,
      p ∈ P_lim → ∀ᶠ m in NonstandardFilter, r_card p m = b := fun p ↦ by
    by_cases hp : p ∈ P_lim
    · obtain ⟨b, hb⟩ := exists_nat_eq_of_isLimitedHyperreal_nat (Finset.mem_filter.mp hp).2
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨1, fun h ↦ absurd h hp⟩
  choose b_lim hb_lim using hb_ex
  let B_lim : ℕ := max 1 (P_lim.sup b_lim)
  have hB1 : 1 ≤ B_lim := le_max_left 1 _
  have hP_lim_ev : ∀ᶠ m in NonstandardFilter, ∀ p ∈ P_lim, r_card p m ≤ B_lim := by
    rw [Finset.eventually_all]
    intro p hp
    filter_upwards [hb_lim p hp] with m hm
    exact hm ▸ (Finset.le_sup hp).trans (le_max_right _ _)
  let F_seq : ∀ m, Subgroup (GL (Fin n) (K m)) := fun m ↦ cutoffSubgroup (ℱ m) B_lim
  have hF_le_ℱ : ∀ m, F_seq m ≤ ℱ m := fun m ↦ cutoffSubgroup_le (ℱ m) B_lim
  have hF_le_G : ∀ m, F_seq m ≤ G m := fun m ↦ (hF_le_ℱ m).trans (hmax m).1
  let C_idx : ℕ := B_lim ^ (n * n)
  have hF_rel_ℱ : ∀ m, (F_seq m).relIndex (ℱ m) ≤ C_idx := fun m ↦ by
    have hℱ_fin : Finite (ℱ m) :=
      Finite.of_injective (Subgroup.inclusion (hmax m).1) (Subgroup.inclusion_injective _)
    exact cutoffSubgroup_relIndex_le (ℱ m) hB1 (g_seq m) (d_ℱ m) (hd_ℱ m)
  have hF_rel_G : ∀ m, (F_seq m).relIndex (G m) ≤ C_idx * N₀ := fun m ↦ by
    rw [← Subgroup.relIndex_mul_relIndex (F_seq m) (ℱ m) (G m) (hF_le_ℱ m) (hmax m).1]
    exact Nat.mul_le_mul (hF_rel_ℱ m) (hℱ_idx m)
  have hlim : IsLimitedHyperreal (Hyperreal.ofSeq fun m ↦ ((F_seq m).relIndex (G m) : ℝ)) := by
    rw [isLimitedHyperreal_def]
    refine ⟨C_idx * N₀, ?_⟩
    have hnonneg : Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) ≤
        Hyperreal.ofSeq (fun m ↦ ((F_seq m).relIndex (G m) : ℝ)) :=
      Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun m ↦ Nat.cast_nonneg _)
    rw [abs_of_nonneg hnonneg]
    change Hyperreal.ofSeq (fun m ↦ ((F_seq m).relIndex (G m) : ℝ)) ≤
      Hyperreal.ofSeq (fun _ ↦ ((C_idx * N₀ : ℕ) : ℝ))
    exact Hyperreal.ofSeq_le_ofSeq.mpr
      (Eventually.of_forall fun m ↦ Nat.cast_le.mpr (hF_rel_G m))
  have hnorm_ev : ∀ m, ((F_seq m).subgroupOf (G m)).Normal := fun m ↦ by
    have hG_norm_ℱ : G m ≤ Subgroup.normalizer (ℱ m : Set (GL (Fin n) (K m))) :=
      (hmax m).normal_of_unique (huniq m)
    have hG_norm_F : G m ≤ Subgroup.normalizer (F_seq m : Set (GL (Fin n) (K m))) :=
      hG_norm_ℱ.trans (normalizer_le_normalizer_cutoffSubgroup (ℱ m) B_lim)
    exact ⟨fun ⟨x, _⟩ hx ⟨g, hg⟩ ↦ (Subgroup.mem_normalizer_iff.mp (hG_norm_F hg) x).mp hx⟩
  have hhat_norm : ∀ g ∈ InternalSubgroup G, ∀ f ∈ InternalSubgroup F_seq,
      g * f * g⁻¹ ∈ InternalSubgroup F_seq :=
    internalSubgroup_normal_of_eventually (Eventually.of_forall hF_le_G)
      (Eventually.of_forall fun m g hg f hf ↦
        (hnorm_ev m).conj_mem ⟨f, hF_le_G m hf⟩ hf ⟨g, hg⟩)
  let rF_card : Fin n × Fin n → ℕ → ℕ := fun p m ↦
    (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard
  have hM_inf_unlim : ∀ p ∈ P_unlim, ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < rF_card p m := by
    intro p hp B
    have hunlim := (Finset.mem_filter.mp hp).2
    filter_upwards [tendsto_nat_of_isUnlimitedHyperreal hunlim (B * C_idx)] with m hm
    have hℱ_fin : Finite (ℱ m) :=
      Finite.of_injective (Subgroup.inclusion (hmax m).1) (Subgroup.inclusion_injective _)
    have hdvd_le : r_card p m ≤ rF_card p m * C_idx :=
      (ratioSet_ncard_le_relIndex_mul (hF_le_ℱ m) (g_seq m) (d_ℱ m) (hd_ℱ m) p.1 p.2).trans
        (Nat.mul_le_mul_left _ (hF_rel_ℱ m))
    by_contra hnot; rw [not_lt] at hnot
    have hmul_le := Nat.mul_le_mul_right C_idx hnot; omega
  let M_seq : ℕ → ℕ := fun m ↦
    if h : P_unlim.Nonempty then min (m + 2) (P_unlim.inf' h fun p ↦ rF_card p m) else m + 2
  have hm2_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < m + 2 := fun B ↦ by
    apply Filter.mem_hyperfilter_of_finite_compl
    exact (Set.finite_Iic B).subset fun m hm ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hm
      exact Set.mem_Iic.mpr (by omega)
  have hM_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < M_seq m := fun B ↦ by
    by_cases hne : P_unlim.Nonempty
    · have hunlim_ev : ∀ᶠ m in NonstandardFilter, ∀ p ∈ P_unlim, B < rF_card p m :=
        (Finset.eventually_all P_unlim).mpr fun p hp ↦ hM_inf_unlim p hp B
      filter_upwards [hm2_inf B, hunlim_ev] with m hm2 hmp
      dsimp only [M_seq]
      rw [dite_eq_left hne]
      exact lt_min hm2 ((Finset.lt_inf'_iff hne).mpr hmp)
    · filter_upwards [hm2_inf B] with m hm2
      dsimp only [M_seq]
      rw [dite_eq_right hne]
      exact hm2
  have hF_mfan_ev : ∀ᶠ m in NonstandardFilter,
      F_seq m ≤ G m ∧ IsMFan (M_seq m) (F_seq m) := by
    filter_upwards [hP_lim_ev, hM_inf 1] with m hm_lim hm2
    refine ⟨hF_le_G m, hm2, g_seq m, fun f hf ↦
      hg_diag m f (conjSubgroup_mono (g_seq m) (hF_le_ℱ m) hf), fun i j ↦ ?_⟩
    let p : Fin n × Fin n := (i, j)
    by_cases hp : p ∈ P_lim
    · left
      ext r; simp only [mem_ratioSet_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨1, by simp, by simp [hr]⟩⟩
      rintro ⟨a, ha, rfl⟩
      have hf_mem : (g_seq m)⁻¹ * glDiagonal a * g_seq m ∈ F_seq m := by
        rwa [← mem_conjSubgroup_iff]
      have hf_ℱ : (g_seq m)⁻¹ * glDiagonal a * g_seq m ∈ ℱ m := hF_le_ℱ m hf_mem
      have ha_eq : d_ℱ m ⟨(g_seq m)⁻¹ * glDiagonal a * g_seq m, hf_ℱ⟩ = a :=
        glDiagonal_injective (by
          rw [← hd_ℱ m ⟨(g_seq m)⁻¹ * glDiagonal a * g_seq m, hf_ℱ⟩]; group)
      have hcut := (mem_cutoffSubgroup_iff_of_diagonal (hd_ℱ m) hf_ℱ).mp hf_mem i j (hm_lim p hp)
      rw [ha_eq] at hcut; rw [hcut, div_self']
    · right
      have hp_unlim : p ∈ P_unlim := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ p, ?_⟩
        rw [isUnlimitedHyperreal_def]; intro hlim_p
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlim_p⟩)
      have hne : P_unlim.Nonempty := ⟨p, hp_unlim⟩
      have hmin : M_seq m ≤ P_unlim.inf' hne fun q ↦ rF_card q m := by
        dsimp only [M_seq]
        rw [dite_eq_left hne]
        exact min_le_right _ _
      exact hmin.trans (Finset.inf'_le (fun q ↦ rF_card q m) hp_unlim)
  have hFan : IsNonstandardFan G (InternalSubgroup F_seq) :=
    isNonstandardFan_of_eventually_isMFan G hM_inf F_seq hF_mfan_ev
  have hmax_nonstd : ∀ F' : Subgroup (GL (Fin n) (UltraproductField K)),
      IsNonstandardFan G F' → F' ≤ InternalSubgroup F_seq := by
    intro F' hF'
    have hF'_copy := hF'; rw [isNonstandardFan_def] at hF'_copy
    obtain ⟨⟨H_seq, hF'_eq, hH_le⟩, P', d', hdiag', hrat'⟩ := hF'_copy
    have hH_mfan : ∀ᶠ m in NonstandardFilter, IsMFan M₀ (H_seq m) :=
      eventually_isMFan_of_isNonstandardFan hF' hF'_eq hH_le hM₀2
    have hH_le_ℱ : ∀ᶠ m in NonstandardFilter, H_seq m ≤ ℱ m := by
      filter_upwards [hH_le, hH_mfan] with m hmG hmMF
      exact le_unique_maximal_of_isMFan (huniq m) hmG hmMF
    have hF'_le_ℱ : F' ≤ InternalSubgroup ℱ := by
      rw [hF'_eq]; exact internalSubgroup_mono_of_eventually hH_le_ℱ
    by_contra hnot_le
    have hex_diff : ∃ f_hat ∈ F', f_hat ∉ InternalSubgroup F_seq := by
      by_contra hall; exact hnot_le fun x hx ↦ by_contra fun hn ↦ hall ⟨x, hx, hn⟩
    obtain ⟨f_hat, hf_hat_F', hf_hat_not⟩ := hex_diff
    have hf_hat_ℱ : f_hat ∈ InternalSubgroup ℱ := hF'_le_ℱ hf_hat_F'
    obtain ⟨f_seq, hf_seq_ev, hf_seq_eq⟩ := mem_internalSubgroup_iff.mp hf_hat_ℱ
    have hf_not_ev : ∀ᶠ m in NonstandardFilter, f_seq m ∉ F_seq m := by
      by_contra hnot; rw [← Ultrafilter.eventually_not] at hnot
      exact hf_hat_not (mem_internalSubgroup_iff.mpr
        ⟨f_seq, hnot.mono fun _ h ↦ not_not.mp h, hf_seq_eq⟩)
    have hbad_pair : ∀ᶠ m in NonstandardFilter, ∃ p : Fin n × Fin n,
        ∃ hf_m : f_seq m ∈ ℱ m,
          r_card p m ≤ B_lim ∧ d_ℱ m ⟨f_seq m, hf_m⟩ p.1 ≠ d_ℱ m ⟨f_seq m, hf_m⟩ p.2 := by
      filter_upwards [hf_seq_ev, hf_not_ev] with m hf_m hf_not
      have hnot_all : ¬ ∀ i j : Fin n,
          (ratioSet (conjSubgroup (g_seq m) (ℱ m)) i j).ncard ≤ B_lim →
          d_ℱ m ⟨f_seq m, hf_m⟩ i = d_ℱ m ⟨f_seq m, hf_m⟩ j := fun hall ↦
        hf_not ((mem_cutoffSubgroup_iff_of_diagonal (hd_ℱ m) hf_m).mpr hall)
      push Not at hnot_all
      obtain ⟨i, j, hij, hne⟩ := hnot_all
      exact ⟨(i, j), hf_m, hij, hne⟩
    have hex_p : ∃ p₀ : Fin n × Fin n, ∀ᶠ m in NonstandardFilter,
        ∃ hf_m : f_seq m ∈ ℱ m,
          r_card p₀ m ≤ B_lim ∧ d_ℱ m ⟨f_seq m, hf_m⟩ p₀.1 ≠ d_ℱ m ⟨f_seq m, hf_m⟩ p₀.2 := by
      by_contra hall; push Not at hall
      have hall_ev : ∀ᶠ m in NonstandardFilter, ∀ p : Fin n × Fin n,
          ∀ hf_m : f_seq m ∈ ℱ m,
            r_card p m ≤ B_lim → d_ℱ m ⟨f_seq m, hf_m⟩ p.1 = d_ℱ m ⟨f_seq m, hf_m⟩ p.2 := by
        rw [Filter.eventually_all]; intro p
        exact (hall p).mono fun m hm hf_m hle ↦ hm hf_m hle
      obtain ⟨m, ⟨p, hf_m, hle, hne⟩, hok⟩ := (hbad_pair.and hall_ev).exists
      exact hne (hok p hf_m hle)
    obtain ⟨p₀, hp₀_ev⟩ := hex_p
    let P_ℱ_seq : ∀ m, GL (Fin n) (K m) := fun m ↦ (g_seq m)⁻¹
    let P_ℱ : GL (Fin n) (UltraproductField K) := (glUltraproductEquiv n K).symm
      (P_ℱ_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
    let d_ℱ_hat : GL (Fin n) (UltraproductField K) → Fin n → UltraproductField K := fun h i ↦
      ((↑(P_ℱ⁻¹ * h * P_ℱ) : Matrix (Fin n) (Fin n) (UltraproductField K)) i i)
    have hconj_ℱ : ∀ h_seq : ∀ m, GL (Fin n) (K m),
        P_ℱ⁻¹ * (glUltraproductEquiv n K).symm
          (h_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) * P_ℱ =
        (glUltraproductEquiv n K).symm
          ((fun m ↦ g_seq m * h_seq m * (g_seq m)⁻¹ : ∀ m, GL (Fin n) (K m)) :
            NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
      intro h_seq
      dsimp only [P_ℱ, P_ℱ_seq]
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
    have hd_ℱ_hat_diag : ∀ h ∈ InternalSubgroup ℱ,
        (↑(P_ℱ⁻¹ * h * P_ℱ) : Matrix (Fin n) (Fin n) (UltraproductField K)) =
          Matrix.diagonal (d_ℱ_hat h) := by
      intro h hh
      obtain ⟨h_seq, hh_ev, rfl⟩ := mem_internalSubgroup_iff.mp hh
      ext i j
      by_cases hij : i = j
      · subst hij; simp [d_ℱ_hat]
      · rw [Matrix.diagonal_apply_ne _ hij, hconj_ℱ h_seq, glUltraproductEquiv_symm_coe_apply,
          ← Filter.Product.coe_zero, Filter.Product.coe_eq]
        filter_upwards [hh_ev] with m hhm
        rw [hd_ℱ m ⟨h_seq m, hhm⟩, coe_glDiagonal, Matrix.diagonal_apply_ne _ hij]
        rfl
    have hd_ℱ_hat_coe : ∀ (h_seq : ∀ m, GL (Fin n) (K m)) (i : Fin n),
        d_ℱ_hat ((glUltraproductEquiv n K).symm
          (h_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) i =
        ((fun m ↦ ((↑(g_seq m * h_seq m * (g_seq m)⁻¹) : Matrix (Fin n) (Fin n) (K m)) i i) :
          ∀ m, K m) : UltraproductField K) := by
      intro h_seq i
      simp only [d_ℱ_hat, hconj_ℱ h_seq, glUltraproductEquiv_symm_coe_apply]
    obtain ⟨τ, hτ⟩ := exists_perm_eq_diag_of_conj_diag
      (fun f hf ↦ hd_ℱ_hat_diag f (hF'_le_ℱ hf)) hdiag'
    let i' : Fin n := τ p₀.1; let j' : Fin n := τ p₀.2
    let S' : Set (UltraproductField K) :=
      {x : UltraproductField K | ∃ f ∈ F', d' f i' / d' f j' = x}
    have hS'_eq : S' =
        {x : UltraproductField K | ∃ f ∈ F', d_ℱ_hat f p₀.1 / d_ℱ_hat f p₀.2 = x} := by
      ext x; simp only [S', Set.mem_ofPred_eq]
      exact ⟨fun ⟨f, hf, hr⟩ ↦ ⟨f, hf, by rw [hτ p₀.1 f hf, hτ p₀.2 f hf, hr]⟩,
        fun ⟨f, hf, hr⟩ ↦ ⟨f, hf, by rw [← hτ p₀.1 f hf, ← hτ p₀.2 f hf, hr]⟩⟩
    have hf_hat_ne : d_ℱ_hat f_hat p₀.1 / d_ℱ_hat f_hat p₀.2 ≠ 1 := by
      have hdet : (Matrix.diagonal (d_ℱ_hat f_hat)).det ≠ 0 := by
        rw [← hd_ℱ_hat_diag f_hat hf_hat_ℱ]
        exact (Matrix.GeneralLinearGroup.det (P_ℱ⁻¹ * f_hat * P_ℱ)).ne_zero
      rw [Matrix.det_diagonal] at hdet
      have hj_nz : d_ℱ_hat f_hat p₀.2 ≠ 0 :=
        fun h0 ↦ hdet (Finset.prod_eq_zero (Finset.mem_univ p₀.2) h0)
      rw [ne_eq, div_eq_one_iff_eq hj_nz, ← hf_seq_eq, hd_ℱ_hat_coe f_seq p₀.1,
        hd_ℱ_hat_coe f_seq p₀.2, Filter.Product.coe_eq]
      intro heq_ev
      obtain ⟨m, heq, hf_m, _, hne⟩ := (heq_ev.and hp₀_ev).exists
      rw [hd_ℱ m ⟨f_seq m, hf_m⟩, coe_glDiagonal, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq] at heq
      exact hne (Units.ext heq)
    have h1_in_S' : (1 : UltraproductField K) ∈ S' := by
      rw [hS'_eq]; refine ⟨1, F'.one_mem, ?_⟩
      have h1_diag := hd_ℱ_hat_diag 1 (InternalSubgroup ℱ).one_mem
      have h1_1 : d_ℱ_hat 1 p₀.1 = 1 := by simpa using (congrFun (congrFun h1_diag p₀.1) p₀.1).symm
      have h1_2 : d_ℱ_hat 1 p₀.2 = 1 := by simpa using (congrFun (congrFun h1_diag p₀.2) p₀.2).symm
      rw [h1_1, h1_2, div_one]
    have hf_in_S' : d_ℱ_hat f_hat p₀.1 / d_ℱ_hat f_hat p₀.2 ∈ S' := by
      rw [hS'_eq]; exact ⟨f_hat, hf_hat_F', rfl⟩
    rcases hrat' (i', j') with hsing | hinf
    · exact hf_hat_ne (hsing hf_in_S' h1_in_S')
    · change S'.Infinite at hinf; rw [hS'_eq] at hinf
      have hdiag_Pℱ : ∀ᶠ m in NonstandardFilter,
          ∀ f ∈ conjSubgroup (P_ℱ_seq m)⁻¹ (ℱ m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a :=
        Eventually.of_forall fun m f hf ↦ by
          dsimp only [P_ℱ_seq] at hf; rw [inv_inv] at hf; exact hg_diag m f hf
      have hncard_ev := eventually_ncard_ratioSet_ge_of_infinite (N := B_lim + 1)
        hF'_le_ℱ (Eventually.of_forall fun m ↦ (hmax m).1) P_ℱ_seq P_ℱ rfl
        d_ℱ_hat (fun h hh ↦ hd_ℱ_hat_diag h (hF'_le_ℱ hh)) hdiag_Pℱ hinf
      obtain ⟨m, hle_nc, _, hle_B, _⟩ := (hncard_ev.and hp₀_ev).exists
      have hconj_eq : conjSubgroup (P_ℱ_seq m)⁻¹ (ℱ m) = conjSubgroup (g_seq m) (ℱ m) := by
        dsimp only [P_ℱ_seq]; rw [inv_inv]
      rw [hconj_eq] at hle_nc
      exact absurd (hle_nc.trans hle_B) (Nat.not_succ_le_self B_lim)
  have hscalar_le : InternalSubgroup (fun m ↦ scalarSubgroup (G m)) ≤ InternalSubgroup F_seq :=
    hmax_nonstd _ (isNonstandardFan_scalarSubgroup G)
  exact ⟨F_seq, hF_le_G, hFan, hscalar_le, hmax_nonstd, hhat_norm, hlim⟩

/-- Over an ultraproduct `UltraproductField K` of algebraically closed fields, every finite-order
element whose order is nonzero in `UltraproductField K` is diagonalizable (`arXiv:2305.00722`,
Section 6). -/
theorem isDiagonalizable_of_finite_order_ultraproduct {n k : ℕ} (K : ℕ → Type*)
    [∀ m, Field (K m)] [∀ m, IsAlgClosed (K m)]
    (hk : (k : UltraproductField K) ≠ 0) {g : GL (Fin n) (UltraproductField K)}
    (hgk : g ^ k = 1) :
    (g : Matrix (Fin n) (Fin n) (UltraproductField K)).IsDiagonalizable := by
  let _ : IsAlgClosed (UltraproductField K) := isAlgClosed_ultraproductField K
  exact isDiagonalizable_of_finite_order hk hgk

/-- Specialization of Jordan's original non-standard formulation to sequences of algebraically
closed fields `K m` and finite subgroups `G m ≤ GL (Fin n) (K m)` with `char (K m) ∤ |G m|`
(`arXiv:2305.00722`, Section 6), establishing both algebraic closure of `UltraproductField K` and
the full unique maximal nonstandard fan theorem without an explicit diagonalizability hypothesis. -/
theorem jordan_original_formulation_of_isAlgClosed.{u} {n : ℕ} (K : ℕ → Type u)
    [∀ m, Field (K m)] [∀ m, IsAlgClosed (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) [∀ m, Finite (G m)]
    (hchar : ∀ m, (Nat.card (G m) : K m) ≠ 0) :
    IsAlgClosed (UltraproductField K) ∧
      ∃ F_seq : ∀ m, Subgroup (GL (Fin n) (K m)),
        (∀ m, F_seq m ≤ G m) ∧
        IsNonstandardFan G (InternalSubgroup F_seq) ∧
        InternalSubgroup (fun m ↦ scalarSubgroup (G m)) ≤ InternalSubgroup F_seq ∧
        (∀ F' : Subgroup (GL (Fin n) (UltraproductField K)),
          IsNonstandardFan G F' → F' ≤ InternalSubgroup F_seq) ∧
        (∀ g ∈ InternalSubgroup G, ∀ f ∈ InternalSubgroup F_seq,
          g * f * g⁻¹ ∈ InternalSubgroup F_seq) ∧
        IsLimitedHyperreal (Hyperreal.ofSeq fun m ↦ ((F_seq m).relIndex (G m) : ℝ)) := by
  refine ⟨isAlgClosed_ultraproductField K, jordan_original_formulation K G fun m g hg ↦ ?_⟩
  let _ : Fintype (G m) := Fintype.ofFinite (G m)
  have hpow : g ^ Nat.card (G m) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hg⟩ : G m)))
  exact isDiagonalizable_of_finite_order (hchar m) hpow

end OriginalFormulation

end Papers.arxiv_2305_00722
