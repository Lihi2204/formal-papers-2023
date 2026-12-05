module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Convex.Continuous

/-!
# Ledoux–Talagrand Contraction Auxiliary Results

Formalizes the Rademacher contraction inequalities (`thm:ledtal`, `cor:ledtal`) from Appendix
Section `sec:aux` of Zihao Chen and Yeshwanth Cherapanamjeri, *Statistical Barriers to
Affine-equivariant Estimation* (`arXiv:2310.10758v1`).

- `ledoux_talagrand_convex_one_sided`, `ledoux_talagrand_convex_posPart`,
  `ledoux_talagrand_convex_one_sided_of_zero`, `ledoux_talagrand_convex_abs_half`:
  Ledoux–Talagrand convex Lipschitz contraction inequalities (`thm:ledtal`).
- `ledoux_talagrand_abs_expect`: expectation contraction corollary (`cor:ledtal`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Real Set Filter ProbabilityTheory
open scoped Topology BigOperators

namespace Papers.arxiv_2310_10758

public section

private lemma abs_sum_le_mul_card {n : ℕ} {g : Fin n → ℝ} {a : ℝ} (hg : ∀ i, |g i| ≤ a) :
    |∑ i, g i| ≤ (n : ℝ) * a :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hg i).trans (by simp)

/-! ### Ledoux–Talagrand convex contraction inequalities (`thm:ledtal`, `cor:ledtal`) -/

private lemma monotone_comp_max_zero {Ψ : ℝ → ℝ} (hΨ : MonotoneOn Ψ (Ici 0)) :
    Monotone (fun t ↦ Ψ (max 0 t)) := fun a b hab ↦
  hΨ (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)

private lemma convexOn_comp_max_zero {Ψ : ℝ → ℝ} (hΨ_mono : MonotoneOn Ψ (Ici 0))
    (hΨ_conv : ConvexOn ℝ (Ici 0) Ψ) : ConvexOn ℝ univ (fun t ↦ Ψ (max 0 t)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnn : 0 ≤ a * max 0 u + b * max 0 v :=
    add_nonneg (mul_nonneg ha (le_max_left 0 u)) (mul_nonneg hb (le_max_left 0 v))
  have hle : max 0 (a * u + b * v) ≤ a * max 0 u + b * max 0 v := max_le hnn
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 u) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 v) hb))
  exact (hΨ_mono (le_max_left 0 _) hnn hle).trans
    (by simpa [smul_eq_mul] using hΨ_conv.2 (le_max_left 0 u) (le_max_left 0 v) ha hb hab)

private lemma four_point_convex_mono_le {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ)
    (hΦ_conv : ConvexOn ℝ univ Φ) {a b c d : ℝ}
    (ha : a ≤ d) (hb : b ≤ d) (hsum : a + b ≤ c + d) :
    Φ a + Φ b ≤ Φ c + Φ d := by
  by_cases hac : a ≤ c
  · exact add_le_add (hΦ_mono hac) (hΦ_mono hb)
  · push Not at hac
    have hcd_pos : 0 < d - c := by linarith
    let t : ℝ := (a - c) / (d - c)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hcd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hcd_pos).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have ha_eq : a = (1 - t) • c + t • d := by
      dsimp only [t, smul_eq_mul]; field_simp [hcd_pos.ne']; ring
    have hb_le : b ≤ t • c + (1 - t) • d := by
      dsimp only [t, smul_eq_mul]
      have heq : t * c + (1 - t) * d = c + d - ((1 - t) * c + t * d) := by ring
      rw [heq, ← smul_eq_mul, ← smul_eq_mul, ← ha_eq]; linarith
    have h1 := hΦ_conv.2 (mem_univ c) (mem_univ d) h1t ht0 (by ring)
    have h2 := (hΦ_mono hb_le).trans (hΦ_conv.2 (mem_univ c) (mem_univ d) ht0 h1t (by ring))
    rw [← ha_eq] at h1
    simp only [smul_eq_mul] at h1 h2
    linarith

private lemma four_point_convex_mono {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ)
    (hΦ_conv : ConvexOn ℝ univ Φ) {a b c d : ℝ} (hmax : max a b ≤ max c d)
    (hsum : a + b ≤ c + d) : Φ a + Φ b ≤ Φ c + Φ d := by
  rcases le_total c d with hcd | hdc
  · rw [max_eq_right hcd] at hmax
    exact four_point_convex_mono_le hΦ_mono hΦ_conv ((le_max_left a b).trans hmax)
      ((le_max_right a b).trans hmax) hsum
  · rw [max_eq_left hdc] at hmax
    rw [add_comm (Φ c) (Φ d)]
    exact four_point_convex_mono_le hΦ_mono hΦ_conv ((le_max_left a b).trans hmax)
      ((le_max_right a b).trans hmax) (by linarith)

private lemma coord_sup' {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (a c d : ι → ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ x y : ℝ, |ψ x - ψ y| ≤ |x - y|) :
    S.sup' hS (fun u ↦ (c u + ψ (a u)) + d u) + S.sup' hS (fun v ↦ (c v - ψ (a v)) + d v) ≤
      S.sup' hS (fun u ↦ (c u + a u) + d u) + S.sup' hS (fun v ↦ (c v - a v) + d v) := by
  obtain ⟨u, hu, h1⟩ := S.exists_mem_eq_sup' hS fun u ↦ (c u + ψ (a u)) + d u
  obtain ⟨v, hv, h2⟩ := S.exists_mem_eq_sup' hS fun v ↦ (c v - ψ (a v)) + d v
  rw [h1, h2]
  have hlip := hψ (a u) (a v)
  rcases le_total (a v) (a u) with huv | huv
  · have hd := (le_abs_self _).trans (hlip.trans_eq (abs_of_nonneg (sub_nonneg.mpr huv)))
    linarith [Finset.le_sup' (fun w ↦ (c w + a w) + d w) hu,
      Finset.le_sup' (fun w ↦ (c w - a w) + d w) hv]
  · have hd : ψ (a u) - ψ (a v) ≤ a v - a u :=
      (le_abs_self _).trans (hlip.trans_eq (by rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]))
    linarith [Finset.le_sup' (fun w ↦ (c w + a w) + d w) hv,
      Finset.le_sup' (fun w ↦ (c w - a w) + d w) hu]

private lemma fin_offset_convex_sup' (n : ℕ) {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (v : ι → Fin n → ℝ) (c : ι → ℝ) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i x y, |φ i x - φ i y| ≤ |x - y|) (hφ0 : ∀ i, φ i 0 = 0)
    {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ) (hΦ_conv : ConvexOn ℝ univ Φ) :
    (𝔼 ε : Fin n → ℤˣ, Φ (S.sup' hS fun u ↦ c u + ∑ i, ((ε i : ℤ) : ℝ) * φ i (v u i))) ≤
      𝔼 ε : Fin n → ℤˣ, Φ (S.sup' hS fun u ↦ c u + ∑ i, ((ε i : ℤ) : ℝ) * v u i) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let cs (s : ℤˣ) (δ : Fin n → ℤˣ) : Fin (n + 1) → ℤˣ := Fin.cons (α := fun _ ↦ ℤˣ) s δ
    have split_exp : ∀ F : (Fin (n + 1) → ℤˣ) → ℝ,
        (𝔼 ε, F ε) = (2 : ℝ)⁻¹ * ((𝔼 δ, F (cs 1 δ)) + 𝔼 δ, F (cs (-1) δ)) := fun F ↦ by
      let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv (fun _ ↦ ℤˣ)
      rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl), ← Finset.univ_product_univ,
        Finset.expect_product, Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
        show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
        show ({1, -1} : Finset ℤˣ).card = 2 by decide]
      push_cast; simp only [e, Fin.consEquiv_apply, cs]; ring
    have sum_cs : ∀ (g : ι → Fin (n + 1) → ℝ) s δ u,
        c u + ∑ i, ((cs s δ i : ℤ) : ℝ) * g u i =
          (c u + ((s : ℤ) : ℝ) * g u 0) + ∑ j, ((δ j : ℤ) : ℝ) * g u j.succ :=
      fun g s δ u ↦ by rw [Fin.sum_univ_succ]; simp [cs]; ring
    rw [split_exp, split_exp]
    simp_rw [sum_cs (fun u i ↦ φ i (v u i)), sum_cs v, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    have hstep : (𝔼 δ : Fin n → ℤˣ,
        (Φ (S.sup' hS fun u ↦ (c u + φ 0 (v u 0)) +
            ∑ j, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ)) +
         Φ (S.sup' hS fun u ↦ (c u - φ 0 (v u 0)) +
            ∑ j, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ)))) ≤
        𝔼 δ : Fin n → ℤˣ,
        (Φ (S.sup' hS fun u ↦ (c u + v u 0) + ∑ j, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ)) +
         Φ (S.sup' hS fun u ↦ (c u - v u 0) + ∑ j, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ))) := by
      refine Finset.expect_le_expect fun δ _ ↦ ?_
      let d (u : ι) : ℝ := ∑ j : Fin n, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ)
      have hmax : max (S.sup' hS fun u ↦ (c u + φ 0 (v u 0)) + d u)
          (S.sup' hS fun u ↦ (c u - φ 0 (v u 0)) + d u) ≤
          max (S.sup' hS fun u ↦ (c u + v u 0) + d u)
          (S.sup' hS fun u ↦ (c u - v u 0) + d u) := by
        have hpt : ∀ sgn : ℝ, |sgn| ≤ 1 → ∀ u ∈ S,
            c u + sgn * φ 0 (v u 0) + d u ≤
              max (S.sup' hS fun w ↦ (c w + v w 0) + d w)
                (S.sup' hS fun w ↦ (c w - v w 0) + d w) := fun sgn hsgn u hu ↦ by
          have hlip : |φ 0 (v u 0)| ≤ |v u 0| := by
            simpa [hφ0 0] using hφ 0 (v u 0) 0
          have hmul : |sgn * φ 0 (v u 0)| ≤ |v u 0| := by
            rw [abs_mul]
            exact (mul_le_mul hsgn hlip (abs_nonneg _) zero_le_one).trans (one_mul _).le
          have h1 : sgn * φ 0 (v u 0) ≤ |v u 0| := (le_abs_self _).trans hmul
          rcases abs_cases (v u 0) with ⟨habs, _⟩ | ⟨habs, _⟩
          · exact (by linarith [habs] : c u + sgn * φ 0 (v u 0) + d u ≤
              (c u + v u 0) + d u).trans
              ((Finset.le_sup' (fun w ↦ (c w + v w 0) + d w) hu).trans (le_max_left _ _))
          · exact (by linarith [habs] : c u + sgn * φ 0 (v u 0) + d u ≤
              (c u - v u 0) + d u).trans
              ((Finset.le_sup' (fun w ↦ (c w - v w 0) + d w) hu).trans (le_max_right _ _))
        exact max_le
          (Finset.sup'_le hS _ fun u hu ↦ by simpa using hpt 1 (by norm_num) u hu)
          (Finset.sup'_le hS _ fun u hu ↦ by
            simpa [sub_eq_add_neg] using hpt (-1) (by norm_num) u hu)
      have hsum := coord_sup' hS (fun u ↦ v u 0) c d (φ 0) (hφ 0)
      exact four_point_convex_mono hΦ_mono hΦ_conv hmax hsum
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib] at hstep
    have h1 := ih (fun u j ↦ v u j.succ) (fun u ↦ c u + v u 0)
      (fun j ↦ φ j.succ) (fun j ↦ hφ j.succ) (fun j ↦ hφ0 j.succ)
    have h2 := ih (fun u j ↦ v u j.succ) (fun u ↦ c u - v u 0)
      (fun j ↦ φ j.succ) (fun j ↦ hφ j.succ) (fun j ↦ hφ0 j.succ)
    change (2 : ℝ)⁻¹ * (_ + _) ≤ (2 : ℝ)⁻¹ * (_ + _)
    linarith

private lemma approx_finset_iSup {𝒯 : Type*} [Nonempty 𝒯] {n : ℕ}
    (g f : (Fin n → ℤˣ) → 𝒯 → ℝ) (hg_bdd : ∀ ε, BddAbove (range (g ε)))
    (hf_bdd : ∀ ε, BddAbove (range (f ε))) {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ)
    (hΦ_cont : Continuous Φ)
    (hfin : ∀ (S : Finset 𝒯) (hS : S.Nonempty),
      (𝔼 ε : Fin n → ℤˣ, Φ (S.sup' hS (g ε))) ≤ 𝔼 ε : Fin n → ℤˣ, Φ (S.sup' hS (f ε))) :
    (𝔼 ε : Fin n → ℤˣ, Φ (⨆ s, g ε s)) ≤ 𝔼 ε : Fin n → ℤˣ, Φ (⨆ s, f ε s) := by
  classical
  have hS_approx : ∀ m : ℕ, ∃ S : Finset 𝒯, ∃ hS : S.Nonempty,
      ∀ ε : Fin n → ℤˣ, (⨆ s, g ε s) - 1 / ((m : ℝ) + 1) ≤ S.sup' hS (g ε) := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hex : ∀ ε : Fin n → ℤˣ, ∃ s : 𝒯, (⨆ t, g ε t) - 1 / ((m : ℝ) + 1) < g ε s := fun ε ↦ by
      obtain ⟨_, ⟨s, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (range_nonempty (g ε)) (sub_lt_self _ hpos)
      exact ⟨s, hlt⟩
    choose s_fn hs_lt using hex
    let S : Finset 𝒯 := Finset.univ.image s_fn
    have hS : S.Nonempty := ⟨s_fn (fun _ ↦ 1), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact ⟨S, hS, fun ε ↦ (hs_lt ε).le.trans
      (Finset.le_sup' (g ε) (Finset.mem_image_of_mem _ (Finset.mem_univ ε)))⟩
  choose S hS hS_lt using hS_approx
  have htend : Tendsto (fun m ↦ 𝔼 ε : Fin n → ℤˣ, Φ ((S m).sup' (hS m) (g ε)))
      atTop (𝓝 (𝔼 ε : Fin n → ℤˣ, Φ (⨆ s, g ε s))) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    refine (tendsto_finsetSum Finset.univ fun ε _ ↦
      hΦ_cont.continuousAt.tendsto.comp ?_).div_const _
    have h1 : Tendsto (fun m : ℕ ↦ (⨆ s, g ε s) - 1 / ((m : ℝ) + 1)) atTop
        (𝓝 (⨆ s, g ε s)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [one_div] using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m ↦ hS_lt m ε)
      (fun m ↦ Finset.sup'_le _ _ fun s _ ↦ le_ciSup (hg_bdd ε) s)
  refine le_of_tendsto htend (Eventually.of_forall fun m ↦ (hfin (S m) (hS m)).trans ?_)
  exact Finset.expect_le_expect fun ε _ ↦
    hΦ_mono (Finset.sup'_le _ _ fun s _ ↦ le_ciSup (hf_bdd ε) s)

private lemma rademacher_abs_mul_le (ε : ℤˣ) (r : ℝ) : |((ε : ℤ) : ℝ) * r| ≤ |r| := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

private lemma contraction_abs_le {𝒯 : Type*} {n : ℕ} {x : Fin n → 𝒯 → ℝ} {M : ℝ}
    (hM : ∀ i s, |x i s| ≤ M) {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) (i : Fin n) (s : 𝒯) : |φ i (x i s)| ≤ M := by
  have h := hφ_lip i (x i s) 0
  rw [hφ_zero i, sub_zero, sub_zero] at h
  exact h.trans (hM i s)

private lemma bddAbove_rademacher_sum {𝒯 : Type*} {n : ℕ} {y : Fin n → 𝒯 → ℝ} {M : ℝ}
    (hy : ∀ i s, |y i s| ≤ M) (ε : Fin n → ℤˣ) :
    BddAbove (range fun s ↦ ∑ i, ((ε i : ℤ) : ℝ) * y i s) :=
  ⟨(n : ℝ) * M, by
    rintro _ ⟨s, rfl⟩
    exact (le_abs_self _).trans
      (abs_sum_le_mul_card fun i ↦ (rademacher_abs_mul_le (ε i) _).trans (hy i s))⟩

/-- **Ledoux–Talagrand convex contraction inequality** (`thm:ledtal`, full-`ℝ` form): for any
bounded family `x : Fin n → 𝒯 → ℝ`, `1`-Lipschitz contractions `φ i` with `φ i 0 = 0`, and
convex nondecreasing `Ψ : ℝ → ℝ`,
`𝔼 ε, Ψ (⨆ s, ∑ i, ε i * φ i (x i s)) ≤ 𝔼 ε, Ψ (⨆ s, ∑ i, ε i * x i s)`. -/
theorem ledoux_talagrand_convex_one_sided {𝒯 : Type*} [Nonempty 𝒯] {n : ℕ}
    {x : Fin n → 𝒯 → ℝ} (hxbdd : ∃ M, ∀ i s, |x i s| ≤ M)
    {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) {Ψ : ℝ → ℝ}
    (hΨ_mono : Monotone Ψ) (hΨ_conv : ConvexOn ℝ univ Ψ) :
    (𝔼 ε : Fin n → ℤˣ, Ψ (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s))) ≤
      𝔼 ε : Fin n → ℤˣ, Ψ (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * x i s) := by
  obtain ⟨M, hM⟩ := hxbdd
  have hcont : Continuous Ψ := continuousOn_univ.mp (hΨ_conv.continuousOn isOpen_univ)
  have hb_g := bddAbove_rademacher_sum (contraction_abs_le hM hφ_lip hφ_zero)
  have hb_f := bddAbove_rademacher_sum hM
  refine approx_finset_iSup _ _ hb_g hb_f hΨ_mono hcont fun S hS ↦ ?_
  simpa using fin_offset_convex_sup' n hS (fun s i ↦ x i s) (fun _ ↦ 0) φ hφ_lip hφ_zero
    hΨ_mono hΨ_conv

/-- **Ledoux–Talagrand convex contraction inequality** (`thm:ledtal`, positive-part form on
`[0, ∞)`): for any convex nondecreasing `Ψ : [0, ∞) → ℝ`,
`𝔼 ε, Ψ (max 0 (⨆ s, ∑ i, ε i * φ i (x i s))) ≤ 𝔼 ε, Ψ (max 0 (⨆ s, ∑ i, ε i * x i s))`. -/
theorem ledoux_talagrand_convex_posPart {𝒯 : Type*} [Nonempty 𝒯] {n : ℕ}
    {x : Fin n → 𝒯 → ℝ} (hxbdd : ∃ M, ∀ i s, |x i s| ≤ M)
    {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) {Ψ : ℝ → ℝ}
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) (hΨ_conv : ConvexOn ℝ (Ici 0) Ψ) :
    (𝔼 ε : Fin n → ℤˣ, Ψ (max 0 (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)))) ≤
      𝔼 ε : Fin n → ℤˣ, Ψ (max 0 (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * x i s)) :=
  ledoux_talagrand_convex_one_sided hxbdd hφ_lip hφ_zero
    (monotone_comp_max_zero hΨ_mono) (convexOn_comp_max_zero hΨ_mono hΨ_conv)

/-- **Ledoux–Talagrand convex contraction inequality** (`thm:ledtal`, one-sided `[0, ∞)` form
when `𝒯` contains a zero vector `∀ i, x i s₀ = 0`). -/
theorem ledoux_talagrand_convex_one_sided_of_zero {𝒯 : Type*} {n : ℕ}
    {x : Fin n → 𝒯 → ℝ} (hxbdd : ∃ M, ∀ i s, |x i s| ≤ M)
    (hx_zero : ∃ s₀, ∀ i, x i s₀ = 0)
    {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) {Ψ : ℝ → ℝ}
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) (hΨ_conv : ConvexOn ℝ (Ici 0) Ψ) :
    (𝔼 ε : Fin n → ℤˣ, Ψ (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s))) ≤
      𝔼 ε : Fin n → ℤˣ, Ψ (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * x i s) := by
  obtain ⟨s₀, hs₀⟩ := hx_zero
  have : Nonempty 𝒯 := ⟨s₀⟩
  obtain ⟨M, hM⟩ := hxbdd
  have hmax_φ : ∀ ε : Fin n → ℤˣ, max 0 (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)) =
      ⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s) := fun ε ↦ max_eq_right <| by
    have hb := bddAbove_rademacher_sum (contraction_abs_le hM hφ_lip hφ_zero) ε
    have h0 : ∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s₀) = 0 := by simp [hs₀, hφ_zero]
    exact h0 ▸ le_ciSup hb s₀
  have hmax_x : ∀ ε : Fin n → ℤˣ, max 0 (⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * x i s) =
      ⨆ s, ∑ i, ((ε i : ℤ) : ℝ) * x i s := fun ε ↦ max_eq_right <| by
    have hb := bddAbove_rademacher_sum hM ε
    have h0 : ∑ i, ((ε i : ℤ) : ℝ) * x i s₀ = 0 := by simp [hs₀]
    exact h0 ▸ le_ciSup hb s₀
  simpa only [hmax_φ, hmax_x] using
    ledoux_talagrand_convex_posPart ⟨M, hM⟩ hφ_lip hφ_zero hΨ_mono hΨ_conv

/-- **Ledoux–Talagrand convex contraction inequality** (`thm:ledtal`, two-sided form with factor
`1 / 2`): for any bounded family `x : Fin n → 𝒯 → ℝ`, `1`-Lipschitz `φ i` with `φ i 0 = 0`, and
convex nondecreasing `Ψ : [0, ∞) → ℝ`,
`𝔼 ε, Ψ ((1 / 2 : ℝ) * ⨆ s, |∑ i, ε i * φ i (x i s)|) ≤ 𝔼 ε, Ψ (⨆ s, |∑ i, ε i * x i s|)`. -/
theorem ledoux_talagrand_convex_abs_half {𝒯 : Type*} [Nonempty 𝒯] {n : ℕ}
    {x : Fin n → 𝒯 → ℝ} (hxbdd : ∃ M, ∀ i s, |x i s| ≤ M)
    {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) {Ψ : ℝ → ℝ}
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) (hΨ_conv : ConvexOn ℝ (Ici 0) Ψ) :
    (𝔼 ε : Fin n → ℤˣ, Ψ ((1 / 2 : ℝ) * ⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|)) ≤
      𝔼 ε : Fin n → ℤˣ, Ψ (⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * x i s|) := by
  classical
  obtain ⟨M, hM⟩ := hxbdd
  let Φ : ℝ → ℝ := fun t ↦ Ψ (max 0 t)
  have hΦ_mono : Monotone Φ := monotone_comp_max_zero hΨ_mono
  have hΦ_conv : ConvexOn ℝ univ Φ := convexOn_comp_max_zero hΨ_mono hΨ_conv
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp (hΦ_conv.continuousOn isOpen_univ)
  have hφ_abs := contraction_abs_le hM hφ_lip hφ_zero
  have hb_g : ∀ ε : Fin n → ℤˣ,
      BddAbove (range fun s ↦ (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) := fun ε ↦
    ⟨(1 / 2 : ℝ) * ((n : ℝ) * M), by
      rintro _ ⟨s, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (abs_sum_le_mul_card fun i ↦ (rademacher_abs_mul_le (ε i) _).trans (hφ_abs i s))
        (by positivity)⟩
  have hb_f : ∀ ε : Fin n → ℤˣ,
      BddAbove (range fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * x i s|) := fun ε ↦
    ⟨(n : ℝ) * M, by
      rintro _ ⟨s, rfl⟩
      exact abs_sum_le_mul_card fun i ↦ (rademacher_abs_mul_le (ε i) _).trans (hM i s)⟩
  have hnn_g : ∀ ε : Fin n → ℤˣ,
      0 ≤ ⨆ s, (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)| := fun ε ↦ by
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans
      (le_ciSup (hb_g ε) (Classical.arbitrary 𝒯))
  have hnn_f : ∀ ε : Fin n → ℤˣ, 0 ≤ ⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * x i s| := fun ε ↦
    (abs_nonneg _).trans (le_ciSup (hb_f ε) (Classical.arbitrary 𝒯))
  have hlhs_eq : ∀ ε : Fin n → ℤˣ,
      Ψ ((1 / 2 : ℝ) * ⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) =
        Φ (⨆ s, (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) := fun ε ↦ by
    rw [Real.mul_iSup_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [Φ]; rw [max_eq_right (hnn_g ε)]
  have hrhs_eq : ∀ ε : Fin n → ℤˣ,
      Ψ (⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * x i s|) =
        Φ (⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * x i s|) := fun ε ↦ by
    dsimp only [Φ]; rw [max_eq_right (hnn_f ε)]
  simp_rw [hlhs_eq, hrhs_eq]
  refine approx_finset_iSup _ _ hb_g hb_f hΦ_mono hΦ_cont fun S hS ↦ ?_
  let T : Finset (Option 𝒯) := insert none (S.image some)
  have hT : T.Nonempty := Finset.insert_nonempty none _
  let x' : Fin n → Option 𝒯 → ℝ := fun i ↦ Option.elim' 0 (fun s ↦ x i s)
  let U : (Fin n → ℤˣ) → ℝ := fun ε ↦ T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (x' i t)
  let V : (Fin n → ℤˣ) → ℝ := fun ε ↦ T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * x' i t
  have hU_nn : ∀ ε, 0 ≤ U ε := fun ε ↦
    (show ∑ i, ((ε i : ℤ) : ℝ) * φ i (x' i none) = 0 by simp [x', hφ_zero]).symm.trans_le
      (Finset.le_sup' (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (x' i t))
        (Finset.mem_insert_self none _))
  have h1 : (𝔼 ε : Fin n → ℤˣ,
      Φ (S.sup' hS fun s ↦ (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|)) ≤
      𝔼 ε : Fin n → ℤˣ, Φ (U ε) := by
    have hpt : ∀ ε : Fin n → ℤˣ,
        Φ (S.sup' hS fun s ↦ (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) ≤
          (1 / 2 : ℝ) * Φ (U ε) + (1 / 2 : ℝ) * Φ (U (-ε)) := fun ε ↦ by
      have hsup_le : (S.sup' hS fun s ↦ (1 / 2 : ℝ) * |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) ≤
          (1 / 2 : ℝ) * U ε + (1 / 2 : ℝ) * U (-ε) := by
        rw [← mul_add]; refine Finset.sup'_le hS _ fun s hs ↦ ?_
        refine mul_le_mul_of_nonneg_left (abs_le'.mpr ⟨?_, ?_⟩) (by positivity)
        · exact le_add_of_le_of_nonneg
            (Finset.le_sup' (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (x' i t))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hs))) (hU_nn (-ε))
        · have hneg_sum : -(∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)) =
              ∑ i, (((-ε) i : ℤ) : ℝ) * φ i (x' i (some s)) := by
            simp [x', Finset.sum_neg_distrib]
          exact hneg_sum.trans_le (le_add_of_nonneg_of_le (hU_nn ε)
            (Finset.le_sup' (fun t ↦ ∑ i, (((-ε) i : ℤ) : ℝ) * φ i (x' i t))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hs))))
      exact (hΦ_mono hsup_le).trans (by
        simpa [smul_eq_mul] using hΦ_conv.2 (mem_univ (U ε)) (mem_univ (U (-ε)))
          (by positivity) (by positivity) (by ring))
    have hneg_exp : (𝔼 ε : Fin n → ℤˣ, Φ (U (-ε))) = 𝔼 ε : Fin n → ℤˣ, Φ (U ε) :=
      Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ rfl
    have hexp := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ℤˣ))) fun ε _ ↦ hpt ε
    simp_rw [Finset.expect_add_distrib, ← Finset.mul_expect, hneg_exp] at hexp
    linarith
  have h2 : (𝔼 ε : Fin n → ℤˣ, Φ (U ε)) ≤ 𝔼 ε : Fin n → ℤˣ, Φ (V ε) := by
    simpa [U, V] using fin_offset_convex_sup' n hT (fun t i ↦ x' i t) (fun _ ↦ 0) φ hφ_lip
      hφ_zero hΦ_mono hΦ_conv
  have h3 : (𝔼 ε : Fin n → ℤˣ, Φ (V ε)) ≤
      𝔼 ε : Fin n → ℤˣ, Φ (S.sup' hS fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * x i s|) :=
    Finset.expect_le_expect fun ε _ ↦ hΦ_mono <| Finset.sup'_le hT _ fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htS
      · obtain ⟨s₁, hs₁⟩ := id hS
        rw [show (∑ i, ((ε i : ℤ) : ℝ) * x' i none) = 0 by simp [x']]
        exact (abs_nonneg _).trans (Finset.le_sup' (fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * x i s|) hs₁)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htS
        exact (le_abs_self _).trans (Finset.le_sup' (fun s ↦ |∑ i, ((ε i : ℤ) : ℝ) * x i s|) hs)
  exact h1.trans (h2.trans h3)

/-- **Ledoux–Talagrand expectation contraction** (`cor:ledtal`): the `Ψ = id` specialization of
`ledoux_talagrand_convex_abs_half`:
`𝔼 ε, ⨆ s, |∑ i, ε i * φ i (x i s)| ≤ 2 * 𝔼 ε, ⨆ s, |∑ i, ε i * x i s|`. -/
theorem ledoux_talagrand_abs_expect {𝒯 : Type*} [Nonempty 𝒯] {n : ℕ}
    {x : Fin n → 𝒯 → ℝ} (hxbdd : ∃ M, ∀ i s, |x i s| ≤ M)
    {φ : Fin n → ℝ → ℝ} (hφ_lip : ∀ i a b, |φ i a - φ i b| ≤ |a - b|)
    (hφ_zero : ∀ i, φ i 0 = 0) :
    (𝔼 ε : Fin n → ℤˣ, ⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * φ i (x i s)|) ≤
      2 * 𝔼 ε : Fin n → ℤˣ, ⨆ s, |∑ i, ((ε i : ℤ) : ℝ) * x i s| := by
  have h := ledoux_talagrand_convex_abs_half hxbdd hφ_lip hφ_zero (Ψ := id)
    (fun _ _ _ _ h ↦ h) (convexOn_id (convex_Ici 0))
  simp only [id_eq, ← Finset.mul_expect] at h
  linarith

end

end Papers.arxiv_2310_10758
