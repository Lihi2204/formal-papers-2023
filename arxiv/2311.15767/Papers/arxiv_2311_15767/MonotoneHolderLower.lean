module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.HomogeneousSettings

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Adaptive Lower Bound for Example 1 (`monotoneHolderSet`)

Formalizes the sharp adaptive lower bound `Ω((log n) / n)` on the Korneichuk monotone
`α`-Hölder class `monotoneHolderSet α` for `0 < α < 1`, complementing the upper bound
`monotoneHolder_adaptive_minErr_log_rate` (`O((log n) / n)`) and showing that the exact rate
is `Θ((log n) / n)` (in particular, `O(n⁻¹)` does not hold literally, confirming that
`Krieg_Kritzer_Accepted_Manuscript_2024.tex:847` "of polynomial order `n⁻¹`" refers to
`O(n ^ (-p))` for all `p < 1` as proved in `monotoneHolder_adaptive_minErr_poly_rate`).

## Main declarations

* `Papers.arxiv_2311_15767.monotoneHolder_adaptive_minErr_log_lower`: adaptive lower bound
  `c * (Real.log n / n) ≤ minErr n id (monotoneHolderSet α) evalInfoIcc` for `0 < α < 1`.
* `Papers.arxiv_2311_15767.monotoneHolder_adaptive_not_inv_n`: disproof of a literal
  `O(n⁻¹)` adaptive upper bound on `monotoneHolderSet α` for `0 < α < 1`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace Papers.arxiv_2311_15767

private lemma minErr_anti' {𝕂 ℱ 𝒢 : Type*} [NormedAddCommGroup 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hΛ : Λ.Nonempty)
    {m n : ℕ} (hmn : m ≤ n) :
    minErr n S F Λ ≤ minErr m S F Λ := by
  obtain ⟨L₀, hL₀⟩ := hΛ
  rw [minErr_def, minErr_def]
  refine le_iInf fun A ↦ ?_
  let N' : InfoMapping n 𝕂 ℱ Λ :=
    { selector := fun j prev ↦
        if hj : j.1 < m then A.info.selector ⟨j.1, hj⟩ (fun i ↦ prev ⟨i.1, i.2⟩) else L₀
      mem_pool := fun j prev ↦ by dsimp only; split_ifs <;> [exact A.info.mem_pool _ _; exact hL₀] }
  let A' : Alg n 𝕂 ℱ 𝒢 Λ :=
    ⟨N', fun y ↦ A.recovery (fun i : Fin m ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩)⟩
  have hprefix : ∀ (f : ℱ) (t : ℕ) (ht : t ≤ m),
      N'.evalPrefix f t (ht.trans hmn) = A.info.evalPrefix f t ht := by
    intro f t ht
    induction t with
    | zero => ext i; exact Fin.elim0 i
    | succ t ih =>
        ext i
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
        · have hi_last : i = Fin.last t := Fin.ext hit
          subst hi_last
          rw [N'.evalPrefix_succ_last f (ht.trans hmn), A.info.evalPrefix_succ_last f ht]
          dsimp only [N']
          split_ifs with hlt
          · rw [ih (Nat.le_of_succ_le ht)]
          · exact absurd ht hlt
        · rw [N'.evalPrefix_succ_lt f (ht.trans hmn) i hit, A.info.evalPrefix_succ_lt f ht i hit]
          exact congrFun (ih (Nat.le_of_succ_le ht)) ⟨i.1, hit⟩
  have hNeval : ∀ f : ℱ,
      (fun i : Fin m ↦ N'.eval f ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩) = A.info.eval f := by
    intro f; ext i
    have hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ : Fin n) = Fin.castLE hmn i := rfl
    rw [InfoMapping.eval_def, hi, N'.evalPrefix_castLE f hmn le_rfl i,
      hprefix f m le_rfl, A.info.eval_def]
  have heval : A'.eval = A.eval := by ext f; simp only [A', Alg.eval_apply, hNeval f]
  refine (iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦ worstCaseErr B.eval S F) A').trans ?_
  rw [heval]

private lemma abs_clamp_sub_clamp_le' (u v c : ℝ) :
    |max (min u c) 0 - max (min v c) 0| ≤ |u - v| := by
  have hmax : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left b 0, le_abs_self (a - b)])
      (le_add_of_le_of_nonneg (le_max_right b 0) (abs_nonneg _)))
  have hmin : ∀ a b : ℝ, min a c - min b c ≤ |a - b| := fun a b ↦ by
    have hle : min a c - |a - b| ≤ min b c :=
      le_min (by linarith [min_le_left a c, le_abs_self (a - b)])
        (by linarith [min_le_right a c, abs_nonneg (a - b)])
    linarith
  refine (abs_sub_le_iff.mpr ⟨hmax _ _, by rw [abs_sub_comm]; exact hmax _ _⟩).trans ?_
  exact abs_sub_le_iff.mpr ⟨hmin u v, by rw [abs_sub_comm]; exact hmin v u⟩

private noncomputable def advTerm (α δ u x : ℝ) : ℝ :=
  (max (min (x - u) δ) 0) ^ α

private lemma advTerm_nonneg (α δ u x : ℝ) : 0 ≤ advTerm α δ u x :=
  Real.rpow_nonneg (le_max_right _ _) α

private lemma advTerm_mono {α δ u : ℝ} (hα : 0 ≤ α) : Monotone (advTerm α δ u) := by
  intro x y hxy
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max_right 0 (min_le_min_right δ (sub_le_sub_right hxy u))) hα

private lemma advTerm_le_rpow {α δ u x : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    advTerm α δ u x ≤ δ ^ α :=
  Real.rpow_le_rpow (le_max_right _ _) (max_le (min_le_right _ _) hδ) hα

private lemma advTerm_eq_zero_of_le {α δ u x : ℝ} (hα : α ≠ 0) (hxu : x ≤ u) :
    advTerm α δ u x = 0 := by
  have hmax : max (min (x - u) δ) 0 = 0 :=
    max_eq_right ((min_le_left _ _).trans (sub_nonpos.mpr hxu))
  simp [advTerm, hmax, Real.zero_rpow hα]

private lemma advTerm_eq_rpow_of_le {α δ u x : ℝ} (hδ : 0 ≤ δ) (hux : u + δ ≤ x) :
    advTerm α δ u x = δ ^ α := by
  have hmin : min (x - u) δ = δ := min_eq_right (by linarith)
  simp [advTerm, hmin, max_eq_left hδ]

private lemma advTerm_sub_le_rpow {α δ u x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |advTerm α δ u x - advTerm α δ u y| ≤ |x - y| ^ α := by
  calc
    |advTerm α δ u x - advTerm α δ u y|
        ≤ |max (min (x - u) δ) 0 - max (min (y - u) δ) 0| ^ α :=
          Real.abs_rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hα0.le hα1
    _ ≤ |(x - u) - (y - u)| ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_clamp_sub_clamp_le' _ _ _) hα0.le
    _ = |x - y| ^ α := by ring_nf

private lemma continuous_sum_fin {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact (hfa.add hfs).congr fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm

private noncomputable def advFuncVal {M : ℕ} (α δ : ℝ) (u : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ r : Fin M, advTerm α δ (u r) x

private noncomputable def advFunc {M : ℕ} (α δ : ℝ) (hα : 0 ≤ α) (u : Fin M → ℝ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ advFuncVal α δ u x.1,
    continuous_sum_fin Finset.univ (fun r (x : Set.Icc (0 : ℝ) 1) ↦ advTerm α δ (u r) x.1)
      fun _r _ ↦
        ((((continuous_subtype_val.sub continuous_const).min continuous_const).max
          continuous_const).rpow_const fun _ ↦ Or.inr hα)⟩

private lemma advFunc_apply {M : ℕ} (α δ : ℝ) (hα : 0 ≤ α) (u : Fin M → ℝ)
    (x : Set.Icc (0 : ℝ) 1) :
    advFunc α δ hα u x = advFuncVal α δ u x.1 :=
  rfl

private lemma delta_rpow_alpha {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α) :
    (((8 * M : ℕ) : ℝ) ^ (-1 / α)) ^ α = 1 / (8 * M : ℝ) := by
  have hkpos : (0 : ℝ) < ((8 * M : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_mul hkpos.le, neg_div, neg_mul, one_div_mul_cancel hα0.ne',
    Real.rpow_neg_one, one_div]
  push_cast; rfl

private lemma advFunc_mem {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u : Fin M → ℝ}
    (hu : ∀ r : Fin M,
      (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ u r ∧
        u r + ((8 * M : ℕ) : ℝ) ^ (-1 / α) ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ)) :
    advFunc α (((8 * M : ℕ) : ℝ) ^ (-1 / α)) hα0.le u ∈ monotoneHolderSet α := by
  set δ : ℝ := ((8 * M : ℕ) : ℝ) ^ (-1 / α)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = 1 / (8 * M : ℝ) := by dsimp [δ]; exact delta_rpow_alpha hM hα0
  rw [mem_monotoneHolderSet_iff]
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · rw [advFunc_apply, advFunc_apply]
    exact Finset.sum_le_sum fun r _ ↦ advTerm_mono hα0.le hxy
  have hle : ∀ x y : Set.Icc (0 : ℝ) 1, x.1 ≤ y.1 →
      advFuncVal α δ u y.1 - advFuncVal α δ u x.1 ≤ |x.1 - y.1| ^ α := by
    intro x y hxy
    let S : Finset (Fin M) := Finset.univ.filter fun r ↦ u r < y.1 ∧ x.1 < u r + δ
    have hsum_eq : advFuncVal α δ u y.1 - advFuncVal α δ u x.1 =
        ∑ r ∈ S, (advTerm α δ (u r) y.1 - advTerm α δ (u r) x.1) := by
      rw [advFuncVal, advFuncVal, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun r ↦ u r < y.1 ∧ x.1 < u r + δ)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ (u r < y.1 ∧ x.1 < u r + δ)),
          (advTerm α δ (u r) y.1 - advTerm α δ (u r) x.1) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot := (Finset.mem_filter.mp hr).2
        rcases not_and_or.mp hnot with hyu | hxu
        · have hyu' : y.1 ≤ u r := not_lt.mp hyu
          rw [advTerm_eq_zero_of_le hα0.ne' hyu', advTerm_eq_zero_of_le hα0.ne' (hxy.trans hyu'),
            sub_self]
        · have hxu' : u r + δ ≤ x.1 := not_lt.mp hxu
          rw [advTerm_eq_rpow_of_le hδ0.le (hxu'.trans hxy), advTerm_eq_rpow_of_le hδ0.le hxu',
            sub_self]
      rw [hzero, add_zero]
    rw [hsum_eq]
    by_cases hS0 : S.Nonempty
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.Nonempty.card_pos hS0)) with hcard1 | hcard2
      · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard1.symm
        rw [hr₀, Finset.sum_singleton, abs_sub_comm]
        exact (le_abs_self _).trans (advTerm_sub_le_rpow hα0 hα1)
      · have hcard2' : 2 ≤ S.card := hcard2
        let r₁ : Fin M := S.min' hS0
        let r₂ : Fin M := S.max' hS0
        have hr₁_mem : r₁ ∈ S := Finset.min'_mem S hS0
        have hr₂_mem : r₂ ∈ S := Finset.max'_mem S hS0
        have hr₁_lt_r₂ : r₁.1 < r₂.1 := by
          have hr_ne : r₁ ≠ r₂ := by
            intro heq
            have hle_all : ∀ r ∈ S, r = r₁ := fun r hr ↦
              le_antisymm ((Finset.le_max' S r hr).trans heq.symm.le) (Finset.min'_le S r hr)
            have hsub : S ⊆ {r₁} := fun r hr ↦ Finset.mem_singleton.mpr (hle_all r hr)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton r₁)
            omega
          exact Fin.lt_def.mp (lt_of_le_of_ne (Finset.min'_le S r₂ hr₂_mem) hr_ne)
        have hcard_le : S.card ≤ r₂.1 - r₁.1 + 1 := by
          have himg : S.image Fin.val ⊆ Finset.Icc r₁.1 r₂.1 := by
            intro v hv
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le S r hr, Finset.le_max' S r hr⟩
          have hle_icc := (Finset.card_image_of_injective S Fin.val_injective).symm.le.trans
            (Finset.card_le_card himg)
          rw [Nat.card_Icc] at hle_icc
          omega
        have hx_lt : x.1 < (2 * (r₁.1 : ℝ) + 1) / (2 * M : ℝ) :=
          (Finset.mem_filter.mp hr₁_mem).2.2.trans_le (hu r₁).2
        have hy_gt : (2 * (r₂.1 : ℝ)) / (2 * M : ℝ) < y.1 :=
          (hu r₂).1.trans_lt (Finset.mem_filter.mp hr₂_mem).2.1
        set d : ℕ := r₂.1 - r₁.1
        have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hr₁_lt_r₂
        have hyx_ge : (d + 1 : ℝ) / (8 * M : ℝ) ≤ y.1 - x.1 := by
          have hMpos : (0 : ℝ) < 2 * M := by positivity
          have hd_real : (r₂.1 : ℝ) - (r₁.1 : ℝ) = (d : ℝ) := by
            rw [← Nat.cast_sub hr₁_lt_r₂.le]
          have h1 : (2 * (d : ℝ) - 1) / (2 * M : ℝ) ≤ y.1 - x.1 := by
            calc
              (2 * (d : ℝ) - 1) / (2 * M : ℝ)
                  = (2 * (r₂.1 : ℝ)) / (2 * M : ℝ) - (2 * (r₁.1 : ℝ) + 1) / (2 * M : ℝ) := by
                    rw [← hd_real]; ring
              _ ≤ y.1 - x.1 := by linarith
          have h2 : ((d : ℝ) + 1) / (8 * M : ℝ) ≤ (2 * (d : ℝ) - 1) / (2 * M : ℝ) := by
            have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            rw [show (2 * (d : ℝ) - 1) / (2 * M : ℝ) = (4 * (2 * (d : ℝ) - 1)) / (8 * M : ℝ) by
              ring]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact h2.trans h1
        have hsum_le : ∑ r ∈ S, (advTerm α δ (u r) y.1 - advTerm α δ (u r) x.1) ≤
            ((d : ℝ) + 1) / (8 * M : ℝ) := by
          calc
            ∑ r ∈ S, (advTerm α δ (u r) y.1 - advTerm α δ (u r) x.1)
                ≤ ∑ _r ∈ S, (1 / (8 * M : ℝ)) := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  linarith [advTerm_le_rpow (u := u r) (x := y.1) hα0.le hδ0.le,
                    advTerm_nonneg α δ (u r) x.1, hδα]
            _ = (S.card : ℝ) / (8 * M : ℝ) := by simp [div_eq_mul_inv]
            _ ≤ ((d : ℝ) + 1) / (8 * M : ℝ) := by
                  gcongr
                  exact_mod_cast hcard_le
        have hyx_pos : 0 < y.1 - x.1 := lt_of_lt_of_le (by positivity) hyx_ge
        have hyx_le1 : y.1 - x.1 ≤ 1 := by linarith [x.2.1, y.2.2]
        have hyx_rpow : y.1 - x.1 ≤ (y.1 - x.1) ^ α := by
          calc
            y.1 - x.1 = (y.1 - x.1) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (y.1 - x.1) ^ α := Real.rpow_le_rpow_of_exponent_ge hyx_pos hyx_le1 hα1
        rw [abs_sub_comm, abs_of_nonneg hyx_pos.le]
        exact (hsum_le.trans hyx_ge).trans hyx_rpow
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS0, Finset.sum_empty]
      exact Real.rpow_nonneg (abs_nonneg _) α
  intro x y
  rw [advFunc_apply, advFunc_apply]
  rcases le_total x.1 y.1 with hxy | hyx
  · have hnn : 0 ≤ advFuncVal α δ u y.1 - advFuncVal α δ u x.1 := by
      dsimp [advFuncVal]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (advTerm_mono hα0.le hxy)
    rw [abs_sub_comm (advFuncVal α δ u x.1), abs_of_nonneg hnn]
    exact hle x y hxy
  · have hnn : 0 ≤ advFuncVal α δ u x.1 - advFuncVal α δ u y.1 := by
      dsimp [advFuncVal]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (advTerm_mono hα0.le hyx)
    rw [abs_of_nonneg hnn, abs_sub_comm x.1 y.1]
    exact hle y x hyx

private lemma advFuncVal_eq_at_interior {M : ℕ} {α : ℝ} (hM : 1 ≤ M) (hα0 : 0 < α)
    {u : Fin M → ℝ}
    (hu : ∀ r : Fin M,
      (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ u r ∧
        u r + ((8 * M : ℕ) : ℝ) ^ (-1 / α) ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ))
    (r₀ : Fin M) {x : ℝ}
    (hx1 : (2 * (r₀.1 : ℝ)) / (2 * M : ℝ) ≤ x)
    (hx2 : x ≤ (2 * (r₀.1 : ℝ) + 1) / (2 * M : ℝ)) :
    advFuncVal α (((8 * M : ℕ) : ℝ) ^ (-1 / α)) u x =
      (r₀.1 : ℝ) / (8 * M : ℝ) + advTerm α (((8 * M : ℕ) : ℝ) ^ (-1 / α)) (u r₀) x := by
  set δ : ℝ := ((8 * M : ℕ) : ℝ) ^ (-1 / α)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = 1 / (8 * M : ℝ) := by dsimp [δ]; exact delta_rpow_alpha hM hα0
  have hsplit : ∀ r : Fin M, advTerm α δ (u r) x =
      if r < r₀ then 1 / (8 * M : ℝ)
      else if r = r₀ then advTerm α δ (u r₀) x
      else 0 := by
    intro r
    split_ifs with hlt heq
    · have hur : u r + δ ≤ x := by
        have hr1 : (2 * (r.1 : ℝ) + 1) ≤ 2 * (r₀.1 : ℝ) := by
          exact_mod_cast (show 2 * r.1 + 1 ≤ 2 * r₀.1 by omega)
        have hdiv : (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ) ≤ (2 * (r₀.1 : ℝ)) / (2 * M : ℝ) :=
          div_le_div_of_nonneg_right hr1 (by positivity)
        exact (hu r).2.trans (hdiv.trans hx1)
      rw [advTerm_eq_rpow_of_le hδ0.le hur, hδα]
    · subst heq; rfl
    · have hgt : r₀ < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hxr : x ≤ u r := by
        have hr1 : 2 * (r₀.1 : ℝ) + 1 ≤ 2 * (r.1 : ℝ) := by
          exact_mod_cast (show 2 * r₀.1 + 1 ≤ 2 * r.1 by omega)
        have hdiv : (2 * (r₀.1 : ℝ) + 1) / (2 * M : ℝ) ≤ (2 * (r.1 : ℝ)) / (2 * M : ℝ) :=
          div_le_div_of_nonneg_right hr1 (by positivity)
        exact hx2.trans (hdiv.trans (hu r).1)
      exact advTerm_eq_zero_of_le hα0.ne' hxr
  rw [advFuncVal, Finset.sum_congr rfl fun r _ ↦ hsplit r]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl r₀),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]
  congr 1
  have hsum : ∑ r ∈ Finset.univ.erase r₀,
      (if r < r₀ then (1 / (8 * M : ℝ)) else if r = r₀ then advTerm α δ (u r₀) x else 0) =
      ∑ r ∈ Finset.univ.filter (· < r₀), (1 / (8 * M : ℝ)) := by
    have h1 : ∑ r ∈ Finset.univ.erase r₀,
        (if r < r₀ then (1 / (8 * M : ℝ)) else if r = r₀ then advTerm α δ (u r₀) x else 0) =
        ∑ r ∈ Finset.univ.erase r₀, (if r < r₀ then (1 / (8 * M : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd h2 (Finset.ne_of_mem_erase hr)
      · rfl
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun r _ ↦ rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hcard : (Finset.univ.filter (· < r₀)).card = r₀.1 := by
    have himg : (Finset.univ.filter (· < r₀)).image Fin.val = Finset.range r₀.1 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨r, hr, hv⟩ ↦ hv ▸ hr, fun hv ↦ ⟨⟨v, hv.trans r₀.2⟩, hv, rfl⟩⟩
    rw [← Finset.card_range r₀.1, ← himg, Finset.card_image_of_injective _ Fin.val_injective]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
  ring

private structure AdvState (M : ℕ) where
  a : Fin M → ℝ
  b : Fin M → ℝ
  q : Fin M → ℕ

private def AdvInv (M : ℕ) (δ : ℝ) (st : AdvState M) (step : ℕ) : Prop :=
  (∀ r : Fin M, (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ st.a r) ∧
  (∀ r : Fin M, st.b r ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ)) ∧
  (∀ r : Fin M, 2 * δ ≤ st.b r - st.a r) ∧
  (∀ r : Fin M, (1 / 2 : ℝ) ^ st.q r * (1 / (2 * M : ℝ)) ≤ st.b r - st.a r) ∧
  ∑ r : Fin M, st.q r ≤ step

private def IsValidU {M : ℕ} (st : AdvState M) (δ : ℝ) (u : Fin M → ℝ) : Prop :=
  ∀ r : Fin M, st.a r ≤ u r ∧ u r + δ ≤ st.b r ∧ (st.b r - st.a r < 4 * δ → u r = st.a r)

private lemma isValidU_a {M : ℕ} {st : AdvState M} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ r : Fin M, 2 * δ ≤ st.b r - st.a r) :
    IsValidU st δ st.a :=
  fun r ↦ ⟨le_rfl, by linarith [hgap r], fun _ ↦ rfl⟩

private lemma isValidU_bounds {M : ℕ} {st : AdvState M} {δ : ℝ} {u : Fin M → ℝ}
    (ha : ∀ r : Fin M, (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ st.a r)
    (hb : ∀ r : Fin M, st.b r ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ))
    (hu : IsValidU st δ u) :
    ∀ r : Fin M,
      (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ u r ∧ u r + δ ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ) :=
  fun r ↦ ⟨(ha r).trans (hu r).1, (hu r).2.1.trans (hb r)⟩

private lemma advFuncVal_eq_of_not_mem {M : ℕ} {α δ : ℝ} (hα0 : 0 < α) (hδ0 : 0 ≤ δ)
    {st : AdvState M} (hgap : ∀ r : Fin M, 2 * δ ≤ st.b r - st.a r)
    {u : Fin M → ℝ} (hu : IsValidU st δ u) {x : ℝ}
    (hx : ∀ r : Fin M, ¬ (st.a r < x ∧ x < st.b r)) :
    advFuncVal α δ u x = advFuncVal α δ st.a x := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases not_and_or.mp (hx r) with hle | hge
  · have hxa : x ≤ st.a r := not_lt.mp hle
    rw [advTerm_eq_zero_of_le hα0.ne' (hxa.trans (hu r).1), advTerm_eq_zero_of_le hα0.ne' hxa]
  · have hbx : st.b r ≤ x := not_lt.mp hge
    have h1 : u r + δ ≤ x := (hu r).2.1.trans hbx
    have h2 : st.a r + δ ≤ x := (by linarith [hgap r] : st.a r + δ ≤ st.b r).trans hbx
    rw [advTerm_eq_rpow_of_le hδ0 h1, advTerm_eq_rpow_of_le hδ0 h2]

private lemma adv_adversary_run {M n : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α)
    (hδ_init : 4 * (((8 * M : ℕ) : ℝ) ^ (-1 / α)) ≤ 1 / (2 * M : ℝ))
    (N : InfoMapping n ℝ C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc) :
    ∀ (t : ℕ) (ht : t ≤ n),
      ∃ (st : AdvState M) (y : Fin t → ℝ),
        AdvInv M (((8 * M : ℕ) : ℝ) ^ (-1 / α)) st t ∧
        ∀ u : Fin M → ℝ, IsValidU st (((8 * M : ℕ) : ℝ) ^ (-1 / α)) u →
          N.evalPrefix (advFunc α (((8 * M : ℕ) : ℝ) ^ (-1 / α)) hα0.le u) t ht = y := by
  classical
  set δ : ℝ := ((8 * M : ℕ) : ℝ) ^ (-1 / α)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = 1 / (8 * M : ℝ) := by dsimp [δ]; exact delta_rpow_alpha hM hα0
  intro t
  induction t with
  | zero =>
      intro ht
      refine ⟨{ a := fun r ↦ (2 * (r.1 : ℝ)) / (2 * M : ℝ)
                b := fun r ↦ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ)
                q := fun _ ↦ 0 }, Fin.elim0, ?_, fun u _ ↦ rfl⟩
      refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun r ↦ ?_, fun r ↦ ?_, by simp⟩
      · have hdiff : (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ) - (2 * (r.1 : ℝ)) / (2 * M : ℝ) =
            1 / (2 * M : ℝ) := by ring
        rw [hdiff]; linarith
      · simp [pow_zero]
        ring_nf; rfl
  | succ t ih =>
      intro ht
      obtain ⟨st, y, ⟨ha, hb, hgap, hpow, hsum⟩, hEq⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨x, hxL⟩ := mem_evalInfoIcc_iff.mp (N.mem_pool ⟨t, ht⟩ y)
      by_cases hex : ∃ r : Fin M, st.a r < x.1 ∧ x.1 < st.b r
      · obtain ⟨r, har, hrb⟩ := hex
        by_cases hsmall : st.b r - st.a r < 4 * δ
        · refine ⟨st, fun i ↦ if hi : i.1 < t then y ⟨i.1, hi⟩ else advFuncVal α δ st.a x.1,
            ⟨ha, hb, hgap, hpow, hsum.trans (Nat.le_succ t)⟩, fun u hu ↦ ?_⟩
          ext i
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
          · have hi_last : i = Fin.last t := Fin.ext hit
            subst hi_last
            rw [N.evalPrefix_succ_last _ ht]
            split_ifs with hlt
            · exact absurd hlt (lt_irrefl t)
            rw [hEq u hu, hxL]; dsimp only; rw [advFunc_apply]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            by_cases hr' : r' = r
            · subst hr'; rw [(hu r').2.2 hsmall]
            · have hnot : ¬ (st.a r' < x.1 ∧ x.1 < st.b r') := by
                rintro ⟨har', hrb'⟩
                rcases lt_or_gt_of_ne hr' with hlt | hgt
                · have h1 : st.b r' ≤ (2 * (r'.1 : ℝ) + 1) / (2 * M : ℝ) := hb r'
                  have h2 : (2 * (r.1 : ℝ)) / (2 * M : ℝ) ≤ st.a r := ha r
                  have h3 : (2 * (r'.1 : ℝ) + 1) / (2 * M : ℝ) ≤
                      (2 * (r.1 : ℝ)) / (2 * M : ℝ) :=
                    div_le_div_of_nonneg_right
                      (by exact_mod_cast (show 2 * r'.1 + 1 ≤ 2 * r.1 by omega)) (by positivity)
                  linarith
                · have h1 : st.b r ≤ (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ) := hb r
                  have h2 : (2 * (r'.1 : ℝ)) / (2 * M : ℝ) ≤ st.a r' := ha r'
                  have h3 : (2 * (r.1 : ℝ) + 1) / (2 * M : ℝ) ≤
                      (2 * (r'.1 : ℝ)) / (2 * M : ℝ) :=
                    div_le_div_of_nonneg_right
                      (by exact_mod_cast (show 2 * r.1 + 1 ≤ 2 * r'.1 by omega)) (by positivity)
                  linarith
              rcases not_and_or.mp hnot with hle | hge
              · have hxa : x.1 ≤ st.a r' := not_lt.mp hle
                rw [advTerm_eq_zero_of_le hα0.ne' (hxa.trans (hu r').1),
                  advTerm_eq_zero_of_le hα0.ne' hxa]
              · have hbx : st.b r' ≤ x.1 := not_lt.mp hge
                have h1 : u r' + δ ≤ x.1 := (hu r').2.1.trans hbx
                have h2 : st.a r' + δ ≤ x.1 :=
                  (by linarith [hgap r'] : st.a r' + δ ≤ st.b r').trans hbx
                rw [advTerm_eq_rpow_of_le hδ0.le h1, advTerm_eq_rpow_of_le hδ0.le h2]
          · rw [N.evalPrefix_succ_lt _ ht i hit, hEq u hu]
            split_ifs with hlt
            · rfl
            · exact absurd hit hlt
        · have hbig : 4 * δ ≤ st.b r - st.a r := not_lt.mp hsmall
          by_cases hmid : x.1 ≤ (st.a r + st.b r) / 2
          · let st' : AdvState M :=
              { a := Function.update st.a r x.1
                b := st.b
                q := Function.update st.q r (st.q r + 1) }
            refine ⟨st', fun i ↦ if hi : i.1 < t then y ⟨i.1, hi⟩ else (r.1 : ℝ) / (8 * M : ℝ),
              ?_, fun u hu ↦ ?_⟩
            · refine ⟨fun r' ↦ ?_, hb, fun r' ↦ ?_, fun r' ↦ ?_, ?_⟩
              · by_cases hr' : r' = r
                · subst hr'; simp only [st', Function.update_self]; exact (ha r').trans har.le
                · simp only [st', Function.update_of_ne hr']; exact ha r'
              · by_cases hr' : r' = r
                · subst hr'; simp only [st', Function.update_self]; linarith
                · simp only [st', Function.update_of_ne hr']; exact hgap r'
              · by_cases hr' : r' = r
                · subst hr'
                  simp only [st', Function.update_self, pow_succ]
                  have hhalf : (st.b r' - st.a r') / 2 ≤ st.b r' - x.1 := by linarith
                  have hpow' := mul_le_mul_of_nonneg_left (hpow r') (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  linarith
                · simp only [st', Function.update_of_ne hr']; exact hpow r'
              · dsimp only [st']
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self,
                  Finset.sum_congr rfl fun r' hr' ↦
                    Function.update_of_ne (Finset.ne_of_mem_erase hr') _ _]
                have hsum_q : st.q r + ∑ r' ∈ Finset.univ.erase r, st.q r' =
                    ∑ r' : Fin M, st.q r' :=
                  Finset.add_sum_erase _ _ (Finset.mem_univ r)
                omega
            · have hu_old : IsValidU st δ u := by
                intro r'
                by_cases hr' : r' = r
                · subst hr'
                  refine ⟨har.le.trans (by simpa [st'] using (hu r').1), (hu r').2.1,
                    fun hlt ↦ absurd hlt (not_lt.mpr hbig)⟩
                · simpa [st', Function.update_of_ne hr'] using hu r'
              ext i
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
              · have hi_last : i = Fin.last t := Fin.ext hit
                subst hi_last
                rw [N.evalPrefix_succ_last _ ht]
                split_ifs with hlt
                · exact absurd hlt (lt_irrefl t)
                rw [hEq u hu_old, hxL]; dsimp only; rw [advFunc_apply]
                have hbd := isValidU_bounds ha hb hu_old
                rw [advFuncVal_eq_at_interior hM hα0 hbd r
                  ((ha r).trans har.le) (hrb.le.trans (hb r))]
                have hxu : x.1 ≤ u r := by simpa [st'] using (hu r).1
                rw [advTerm_eq_zero_of_le hα0.ne' hxu, add_zero]
              · rw [N.evalPrefix_succ_lt _ ht i hit, hEq u hu_old]
                split_ifs with hlt
                · rfl
                · exact absurd hit hlt
          · have hmid' : (st.a r + st.b r) / 2 < x.1 := not_le.mp hmid
            let st' : AdvState M :=
              { a := st.a
                b := Function.update st.b r x.1
                q := Function.update st.q r (st.q r + 1) }
            refine ⟨st',
              fun i ↦ if hi : i.1 < t then y ⟨i.1, hi⟩ else ((r.1 : ℝ) + 1) / (8 * M : ℝ),
              ?_, fun u hu ↦ ?_⟩
            · refine ⟨ha, fun r' ↦ ?_, fun r' ↦ ?_, fun r' ↦ ?_, ?_⟩
              · by_cases hr' : r' = r
                · subst hr'; simp only [st', Function.update_self]; exact hrb.le.trans (hb r')
                · simp only [st', Function.update_of_ne hr']; exact hb r'
              · by_cases hr' : r' = r
                · subst hr'; simp only [st', Function.update_self]; linarith
                · simp only [st', Function.update_of_ne hr']; exact hgap r'
              · by_cases hr' : r' = r
                · subst hr'
                  simp only [st', Function.update_self, pow_succ]
                  have hhalf : (st.b r' - st.a r') / 2 ≤ x.1 - st.a r' := by linarith
                  have hpow' := mul_le_mul_of_nonneg_left (hpow r') (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  linarith
                · simp only [st', Function.update_of_ne hr']; exact hpow r'
              · dsimp only [st']
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self,
                  Finset.sum_congr rfl fun r' hr' ↦
                    Function.update_of_ne (Finset.ne_of_mem_erase hr') _ _]
                have hsum_q : st.q r + ∑ r' ∈ Finset.univ.erase r, st.q r' =
                    ∑ r' : Fin M, st.q r' :=
                  Finset.add_sum_erase _ _ (Finset.mem_univ r)
                omega
            · have hu_old : IsValidU st δ u := by
                intro r'
                by_cases hr' : r' = r
                · subst hr'
                  refine ⟨(hu r').1, le_trans (by simpa [st'] using (hu r').2.1) hrb.le,
                    fun hlt ↦ absurd hlt (not_lt.mpr hbig)⟩
                · simpa [st', Function.update_of_ne hr'] using hu r'
              ext i
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
              · have hi_last : i = Fin.last t := Fin.ext hit
                subst hi_last
                rw [N.evalPrefix_succ_last _ ht]
                split_ifs with hlt
                · exact absurd hlt (lt_irrefl t)
                rw [hEq u hu_old, hxL]; dsimp only; rw [advFunc_apply]
                have hbd := isValidU_bounds ha hb hu_old
                rw [advFuncVal_eq_at_interior hM hα0 hbd r
                  ((ha r).trans har.le) (hrb.le.trans (hb r))]
                have hux : u r + δ ≤ x.1 := by simpa [st'] using (hu r).2.1
                rw [advTerm_eq_rpow_of_le hδ0.le hux, hδα]
                ring
              · rw [N.evalPrefix_succ_lt _ ht i hit, hEq u hu_old]
                split_ifs with hlt
                · rfl
                · exact absurd hit hlt
      · push Not at hex
        refine ⟨st, fun i ↦ if hi : i.1 < t then y ⟨i.1, hi⟩ else advFuncVal α δ st.a x.1,
          ⟨ha, hb, hgap, hpow, hsum.trans (Nat.le_succ t)⟩, fun u hu ↦ ?_⟩
        ext i
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
        · have hi_last : i = Fin.last t := Fin.ext hit
          subst hi_last
          rw [N.evalPrefix_succ_last _ ht]
          split_ifs with hlt
          · exact absurd hlt (lt_irrefl t)
          rw [hEq u hu, hxL]; dsimp only; rw [advFunc_apply]
          exact advFuncVal_eq_of_not_mem hα0 hδ0.le hgap hu
            fun r h ↦ absurd h.2 (not_lt.mpr (hex r h.1))
        · rw [N.evalPrefix_succ_lt _ ht i hit, hEq u hu]
          split_ifs with hlt
          · rfl
          · exact absurd hit hlt

private lemma adv_minErr_lower_of_params {M n : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hgap_cond : 4 * (((8 * M : ℕ) : ℝ) ^ (-1 / α)) ≤ (1 / 2 : ℝ) ^ (n / M) * (1 / (2 * M : ℝ))) :
    ENNReal.ofReal (1 / (16 * M : ℝ)) ≤
      minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc := by
  classical
  set δ : ℝ := ((8 * M : ℕ) : ℝ) ^ (-1 / α)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = 1 / (8 * M : ℝ) := by dsimp [δ]; exact delta_rpow_alpha hM hα0
  have hpow_le_one : (1 / 2 : ℝ) ^ (n / M) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_init : 4 * δ ≤ 1 / (2 * M : ℝ) :=
    hgap_cond.trans (by simpa using mul_le_of_le_one_left (by positivity) hpow_le_one)
  rw [minErr_def]
  refine le_iInf fun A ↦ ?_
  obtain ⟨st, _, ⟨ha, hb, hgap, hpow, hsum⟩, hEq⟩ :=
    adv_adversary_run hM hα0 hδ_init A.info n le_rfl
  have hex_r : ∃ r : Fin M, st.q r ≤ n / M := by
    by_contra hcon
    push Not at hcon
    have hgt : ∀ r : Fin M, n / M + 1 ≤ st.q r := fun r ↦ hcon r
    have hsum_ge : M * (n / M + 1) ≤ ∑ r : Fin M, st.q r := by
      calc
        M * (n / M + 1) = ∑ _r : Fin M, (n / M + 1) := by simp
        _ ≤ ∑ r : Fin M, st.q r := Finset.sum_le_sum fun r _ ↦ hgt r
    have hdiv_mod := Nat.div_add_mod n M
    have hmod_lt := Nat.mod_lt n (by omega : 0 < M)
    have hlt : n < M * (n / M + 1) := by nlinarith
    omega
  obtain ⟨r₀, hr₀⟩ := hex_r
  have hgap_r₀ : 4 * δ ≤ st.b r₀ - st.a r₀ := by
    have hpow_mono : (1 / 2 : ℝ) ^ (n / M) ≤ (1 / 2 : ℝ) ^ st.q r₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr₀
    calc
      4 * δ ≤ (1 / 2 : ℝ) ^ (n / M) * (1 / (2 * M : ℝ)) := hgap_cond
      _ ≤ (1 / 2 : ℝ) ^ st.q r₀ * (1 / (2 * M : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_mono (by positivity)
      _ ≤ st.b r₀ - st.a r₀ := hpow r₀
  let u₁ : Fin M → ℝ := fun r ↦ st.a r
  let u₂ : Fin M → ℝ := Function.update st.a r₀ (st.b r₀ - δ)
  have hu₁ : IsValidU st δ u₁ := isValidU_a hδ0.le hgap
  have hu₂ : IsValidU st δ u₂ := by
    intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [u₂, Function.update_self]
      refine ⟨by linarith [hgap r], by linarith, fun hlt ↦ absurd hlt (not_lt.mpr hgap_r₀)⟩
    · simp only [u₂, Function.update_of_ne hr]
      exact ⟨le_rfl, by linarith [hgap r], fun _ ↦ trivial⟩
  let f₁ := advFunc α δ hα0.le u₁
  let f₂ := advFunc α δ hα0.le u₂
  have hf₁ : f₁ ∈ monotoneHolderSet α :=
    advFunc_mem hM hα0 hα1.le (isValidU_bounds ha hb hu₁)
  have hf₂ : f₂ ∈ monotoneHolderSet α :=
    advFunc_mem hM hα0 hα1.le (isValidU_bounds ha hb hu₂)
  have hNeval : A.info.eval f₁ = A.info.eval f₂ := by
    rw [InfoMapping.eval_def, InfoMapping.eval_def, hEq u₁ hu₁, hEq u₂ hu₂]
  have hAeval : A.eval f₁ = A.eval f₂ := by simp only [Alg.eval_apply, hNeval]
  let z_val : ℝ := (st.a r₀ + st.b r₀) / 2
  have hz_mem : z_val ∈ Set.Icc (0 : ℝ) 1 := by
    have ha0 : (0 : ℝ) ≤ st.a r₀ := (div_nonneg (by positivity) (by positivity)).trans (ha r₀)
    have hb1 : st.b r₀ ≤ 1 := (hb r₀).trans ((div_le_one (by positivity)).mpr (by
      have hr0_lt : r₀.1 < M := r₀.2
      exact_mod_cast (by omega : 2 * r₀.1 + 1 ≤ 2 * M)))
    exact ⟨by dsimp [z_val]; linarith, by dsimp [z_val]; linarith⟩
  let z : Set.Icc (0 : ℝ) 1 := ⟨z_val, hz_mem⟩
  have hzx1 : (2 * (r₀.1 : ℝ)) / (2 * M : ℝ) ≤ z.1 := by
    have : st.a r₀ ≤ z_val := by dsimp [z_val]; linarith
    exact (ha r₀).trans this
  have hzx2 : z.1 ≤ (2 * (r₀.1 : ℝ) + 1) / (2 * M : ℝ) := by
    have : z_val ≤ st.b r₀ := by dsimp [z_val]; linarith
    exact this.trans (hb r₀)
  have hf₁z : f₁ z = ((r₀.1 : ℝ) + 1) / (8 * M : ℝ) := by
    dsimp only [f₁]
    rw [advFunc_apply, advFuncVal_eq_at_interior hM hα0 (isValidU_bounds ha hb hu₁) r₀ hzx1 hzx2]
    have hu1z : u₁ r₀ + δ ≤ z.1 := by dsimp [u₁, z, z_val]; linarith
    rw [advTerm_eq_rpow_of_le hδ0.le hu1z, hδα]
    ring
  have hf₂z : f₂ z = (r₀.1 : ℝ) / (8 * M : ℝ) := by
    dsimp only [f₂]
    rw [advFunc_apply, advFuncVal_eq_at_interior hM hα0 (isValidU_bounds ha hb hu₂) r₀ hzx1 hzx2]
    have hzu2 : z.1 ≤ u₂ r₀ := by
      dsimp [u₂, z, z_val]; rw [Function.update_self]; linarith
    rw [advTerm_eq_zero_of_le hα0.ne' hzu2, add_zero]
  have htri : 1 / (8 * M : ℝ) ≤ ‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖ := by
    have hsub : |f₁ z - f₂ z| ≤ |f₁ z - (A.eval f₁) z| + |f₂ z - (A.eval f₂) z| := by
      rw [← hAeval, show f₁ z - f₂ z = (f₁ z - (A.eval f₁) z) - (f₂ z - (A.eval f₁) z) by ring]
      exact abs_sub _ _
    have hf12 : |f₁ z - f₂ z| = 1 / (8 * M : ℝ) := by
      rw [hf₁z, hf₂z, show ((r₀.1 : ℝ) + 1) / (8 * M : ℝ) - (r₀.1 : ℝ) / (8 * M : ℝ) =
        1 / (8 * M : ℝ) by ring, abs_of_nonneg (by positivity)]
    calc
      1 / (8 * M : ℝ) = |f₁ z - f₂ z| := hf12.symm
      _ ≤ |f₁ z - (A.eval f₁) z| + |f₂ z - (A.eval f₂) z| := hsub
      _ ≤ ‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖ :=
        add_le_add ((f₁ - A.eval f₁).norm_coe_le_norm z) ((f₂ - A.eval f₂).norm_coe_le_norm z)
  have herr_sum : ENNReal.ofReal (1 / (8 * M : ℝ)) ≤
      2 * worstCaseErr A.eval id (monotoneHolderSet α) := by
    rw [worstCaseErr_def]
    calc
      ENNReal.ofReal (1 / (8 * M : ℝ))
          ≤ ENNReal.ofReal (‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖) := ENNReal.ofReal_le_ofReal htri
      _ = (‖id f₁ - A.eval f₁‖₊ : ℝ≥0∞) + (‖id f₂ - A.eval f₂‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          eNorm_eq_nnNorm, eNorm_eq_nnNorm]; rfl
      _ ≤ (⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞)) +
            (⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞)) :=
        add_le_add (le_iSup₂_of_le f₁ hf₁ le_rfl) (le_iSup₂_of_le f₂ hf₂ le_rfl)
      _ = 2 * ⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞) := (two_mul _).symm
  have h16 : ENNReal.ofReal (1 / (16 * M : ℝ)) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (8 * M : ℝ)) := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h16]
  calc
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (8 * M : ℝ))
        ≤ (1 / 2 : ℝ≥0∞) * (2 * worstCaseErr A.eval id (monotoneHolderSet α)) :=
          mul_le_mul_of_nonneg_left herr_sum zero_le
    _ = worstCaseErr A.eval id (monotoneHolderSet α) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Sharp adaptive lower bound `Ω((log n) / n)` on the monotone `α`-Hölder class for
`0 < α < 1`: there exists `c > 0` such that `c * log n / n ≤ minErr n id (monotoneHolderSet α)`
for all `n ≥ 2`. Combined with `monotoneHolder_adaptive_minErr_log_rate`, this shows the exact
adaptive rate is `Θ((log n) / n)`. -/
theorem monotoneHolder_adaptive_minErr_log_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (c * Real.log n / n) ≤
        minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
          (monotoneHolderSet α) evalInfoIcc := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_sub : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  let C : ℝ := 2 * Real.log 2 / (1 / α - 1)
  have hC : 0 < C := div_pos (mul_pos zero_lt_two hlog2) hinv_sub
  let η : ℝ := min C (8 * C)
  have hη : 0 < η := lt_min hC (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hη)
  let N₀ : ℕ := max 4 (Nat.ceil R)
  have hN₀4 : 4 ≤ N₀ := le_max_left _ _
  have hN₀2 : 2 ≤ N₀ := by omega
  let c₀ : ℝ := 1 / (32 * C)
  have hc₀ : 0 < c₀ := by positivity
  have hbig : ∀ n : ℕ, N₀ ≤ n →
      ENNReal.ofReal (c₀ * Real.log n / n) ≤
        minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
          (monotoneHolderSet α) evalInfoIcc := by
    intro n hn
    have hn4 : 4 ≤ n := hN₀4.trans hn
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_n : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnR : R ≤ (n : ℝ) :=
      (Nat.le_ceil R).trans (by exact_mod_cast ((le_max_right 4 _).trans hn))
    have hbd := hR (n : ℝ) hnR
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_n.le,
      abs_of_nonneg (by positivity)] at hbd
    have hbd1 : Real.log n ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hbd8 : Real.log n ≤ (8 * C) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hsqrt_le_n : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = n := Real.rpow_one _
    have h1_le_ratio : 1 ≤ C * (n : ℝ) / Real.log n := by
      rw [le_div_iff₀ hlog_n, one_mul]
      exact hbd1.trans (mul_le_mul_of_nonneg_left hsqrt_le_n hC.le)
    let M : ℕ := Nat.ceil (C * (n : ℝ) / Real.log n)
    have hM_ge_real : C * (n : ℝ) / Real.log n ≤ (M : ℝ) := Nat.le_ceil _
    have hM1 : 1 ≤ M := by exact_mod_cast h1_le_ratio.trans hM_ge_real
    have hM_le_real : (M : ℝ) ≤ 2 * (C * (n : ℝ) / Real.log n) := by
      have hceil : (M : ℝ) < C * (n : ℝ) / Real.log n + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have h8M_ge_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (8 * M : ℝ) := by
      have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 8 * (C * (n : ℝ) / Real.log n) := by
        have hrew : 8 * (C * (n : ℝ) / Real.log n) =
            ((8 * C) * (n : ℝ) ^ (1 / 2 : ℝ) / Real.log n) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            8 * (C * (n : ℝ) / Real.log n)
                = 8 * C * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / Real.log n := by
                  rw [hmul]; ring
            _ = ((8 * C) * (n : ℝ) ^ (1 / 2 : ℝ) / Real.log n) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) ((one_le_div hlog_n).mpr hbd8)
      linarith
    have hlog8M : (1 / 2 : ℝ) * Real.log n ≤ Real.log ((8 * M : ℕ) : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log ((8 * M : ℕ) : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        push_cast; exact h8M_ge_sqrt
      rwa [Real.log_rpow hn_pos] at h1
    have hM_log : (n : ℝ) * Real.log 2 / (1 / α - 1) ≤ (M : ℝ) * Real.log ((8 * M : ℕ) : ℝ) := by
      calc
        (n : ℝ) * Real.log 2 / (1 / α - 1)
            = (C * (n : ℝ) / Real.log n) * ((1 / 2 : ℝ) * Real.log n) := by
          dsimp [C]; field_simp [hlog_n.ne', hinv_sub.ne']
        _ ≤ (M : ℝ) * Real.log ((8 * M : ℕ) : ℝ) :=
          mul_le_mul hM_ge_real hlog8M (by positivity) (by positivity)
    have hgap_cond : 4 * (((8 * M : ℕ) : ℝ) ^ (-1 / α)) ≤
        (1 / 2 : ℝ) ^ (n / M) * (1 / (2 * M : ℝ)) := by
      have hMpos : (0 : ℝ) < M := by positivity
      have hdiv_le : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        exact_mod_cast Nat.div_mul_le_self n M
      have hlog_ineq : ((n / M : ℕ) : ℝ) * Real.log 2 ≤
          (1 / α - 1) * Real.log ((8 * M : ℕ) : ℝ) := by
        calc
          ((n / M : ℕ) : ℝ) * Real.log 2 ≤ ((n : ℝ) / (M : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hdiv_le hlog2.le
          _ ≤ (1 / α - 1) * Real.log ((8 * M : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
            have := mul_le_mul_of_nonneg_left hM_log hinv_sub.le
            rw [mul_div_cancel₀ _ hinv_sub.ne'] at this
            linarith
      have hlog_add : Real.log (((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M)) ≤
          (1 / α) * Real.log ((8 * M : ℕ) : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        linarith
      have hexp : ((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M) ≤ ((8 * M : ℕ) : ℝ) ^ (1 / α) := by
        calc
          ((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M)
              = Real.exp (Real.log (((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M))) :=
                (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((1 / α) * Real.log ((8 * M : ℕ) : ℝ)) := Real.exp_le_exp.mpr hlog_add
          _ = ((8 * M : ℕ) : ℝ) ^ (1 / α) := by
                rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      have hinv : ((8 * M : ℕ) : ℝ) ^ (-1 / α) ≤
          1 / (((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M)) := by
        rw [neg_div, Real.rpow_neg (by positivity)]
        exact (inv_anti₀ (by positivity) hexp).trans_eq (one_div _).symm
      calc
        4 * (((8 * M : ℕ) : ℝ) ^ (-1 / α))
            ≤ 4 * (1 / (((8 * M : ℕ) : ℝ) * (2 : ℝ) ^ (n / M))) :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n / M) * (1 / (2 * M : ℝ)) := by
              rw [one_div_pow]; push_cast; ring
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (adv_minErr_lower_of_params hM1 hα0 hα1 hgap_cond)
    calc
      c₀ * Real.log n / n = 1 / (32 * (C * (n : ℝ) / Real.log n)) := by
        dsimp [c₀]; field_simp [hlog_n.ne', hC.ne', hn_pos.ne']
      _ ≤ 1 / (16 * (M : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
  let c : ℝ := c₀ * (Real.log N₀ / N₀)
  have hlogN₀_pos : 0 < Real.log N₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  have hc_pos : 0 < c := mul_pos hc₀ (div_pos hlogN₀_pos (by positivity))
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  have hΛ : evalInfoIcc.Nonempty :=
    ⟨fun f ↦ f ⟨0, le_rfl, zero_le_one⟩, mem_evalInfoIcc_iff.mpr ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩⟩
  by_cases hn_big : N₀ ≤ n
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hbig n hn_big)
    have hlogN₀_le : Real.log N₀ ≤ (N₀ : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hratio_le1 : Real.log N₀ / (N₀ : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hlogN₀_le
    have hc_le : c ≤ c₀ := mul_le_of_le_one_right hc₀.le hratio_le1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    gcongr
  · have hn_le : n ≤ N₀ := (not_le.mp hn_big).le
    have hN₀_bound := hbig N₀ le_rfl
    have hlog_le : Real.log n ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hratio_le1 : Real.log n / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hlog_le
    have hcle : c * Real.log n / (n : ℝ) ≤ c₀ * Real.log N₀ / (N₀ : ℝ) := by
      rw [mul_div_assoc]
      calc
        c * (Real.log n / (n : ℝ)) ≤ c * 1 := mul_le_mul_of_nonneg_left hratio_le1 hc_pos.le
        _ = c₀ * Real.log N₀ / (N₀ : ℝ) := by dsimp [c]; ring
    exact ((ENNReal.ofReal_le_ofReal hcle).trans hN₀_bound).trans (minErr_anti' hΛ hn_le)

/-- Disproof of a literal `O(n⁻¹)` adaptive upper bound on `monotoneHolderSet α` for
`0 < α < 1`, following immediately from `monotoneHolder_adaptive_minErr_log_lower`. -/
theorem monotoneHolder_adaptive_not_inv_n {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ ENNReal.ofReal (C / n) := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, hlow⟩ := monotoneHolder_adaptive_minErr_log_lower hα0 hα1
  let k : ℕ := max 2 (Nat.ceil (Real.exp ((C + 1) / c)))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hcomb : ENNReal.ofReal (c * Real.log k / k) ≤ ENNReal.ofReal (C / k) :=
    (hlow k hk2).trans (hC k hk1)
  have hreal : c * Real.log k / k ≤ C / k := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
    by_cases hC0 : C ≤ 0
    · have hof0 : ENNReal.ofReal (C / k) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hC0 hk_pos.le)
      rw [hof0, le_zero_iff, ENNReal.ofReal_eq_zero] at hcomb
      have hpos : 0 < c * Real.log k / k := by
        have : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        positivity
      linarith
    · exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (not_le.mp hC0).le hk_pos.le)).mp hcomb
  have hk_pos : (0 : ℝ) < k := by positivity
  have hmul : c * Real.log k ≤ C := by
    have := mul_le_mul_of_nonneg_right hreal hk_pos.le
    rwa [div_mul_cancel₀ _ hk_pos.ne', div_mul_cancel₀ _ hk_pos.ne'] at this
  have hexp_le : Real.exp ((C + 1) / c) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hlog_ge : (C + 1) / c ≤ Real.log k := by
    calc
      (C + 1) / c = Real.log (Real.exp ((C + 1) / c)) := (Real.log_exp _).symm
      _ ≤ Real.log k := Real.log_le_log (Real.exp_pos _) hexp_le
  have hcontra : C + 1 ≤ c * Real.log k := by
    have := mul_le_mul_of_nonneg_left hlog_ge hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith

end Papers.arxiv_2311_15767
