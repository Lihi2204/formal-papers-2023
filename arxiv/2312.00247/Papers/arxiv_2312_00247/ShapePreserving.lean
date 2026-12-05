module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ecem Acar, Sevilay Kirci Serenbay, Saleem
   Yaseen Majeed Al Khalidy, "Note on approximation of truncated Baskakov operators by Fuzzy
   numbers", arXiv:2312.00247 (v1), https://arxiv.org/abs/2312.00247v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00247.Weights

/-!
# Shape-Preserving Properties of Truncated Max-Product Baskakov Operators

Formalization of Section 3 of Ecem Acar, Sevilay K\i rc\i\ Serenbay, and Saleem Yaseen Majeed
Al Khalidy, *Note on approximation of truncated Baskakov operators by Fuzzy numbers*
(`arXiv:2312.00247v1`), proved under standard Lean axioms:

- Characterization of continuous quasi-concave and quasi-convex functions on compact intervals
  `[a, b]` by existence of a turning point (`Definition (Gal)` and `Remark 3.1`):
  `quasiconcaveOn_Icc_iff_exists_turning_point` and `quasiconvexOn_Icc_iff_exists_turning_point`.
- Preservation of unimodality on `[0, 1]` with localization of the turning point and approximation
  bound at the turning point (`Theorem 3`, with repaired `2 / n` bounds):
  `truncatedBaskakovMaxProd_unit_unimodal`.
- Affine extension of unimodality preservation and turning-point localization to arbitrary compact
  intervals `[a, b]` (`Theorem 7`, with repaired bounds):
  `truncatedBaskakovMaxProd_unimodal`.
- Preservation of quasi-concavity, monotonicity, antitonicity, and quasi-convexity on `[a, b]`
  (`Remark` at `main.tex:660-668`): `quasiconcaveOn_truncatedBaskakovMaxProd`,
  `monotoneOn_truncatedBaskakovMaxProd`, `antitoneOn_truncatedBaskakovMaxProd`, and
  `quasiconvexOn_truncatedBaskakovMaxProd`.

## Main declarations
- `Papers.arxiv_2312_00247.quasiconcaveOn_Icc_iff_exists_turning_point`,
  `Papers.arxiv_2312_00247.quasiconvexOn_Icc_iff_exists_turning_point`,
  `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_unit_unimodal`,
  `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_unimodal`,
  `Papers.arxiv_2312_00247.quasiconcaveOn_truncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.monotoneOn_truncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.antitoneOn_truncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.quasiconvexOn_truncatedBaskakovMaxProd`.

## Source correspondence
- `main.tex`: Section 3 (`Theorem 3` `\label{t3}`,
  `Definition (Gal)`, `Remark 3.1` `\label{r3.1}`, `Theorem 7` `\label{t7}`, and `Remark` at
  `main.tex:660-668`).

## Formalization Notes
- `Theorem 3` (`\label{t3}`, `main.tex:431-440`) and `Theorem 7` (`\label{t7}`,
  `main.tex:602-612`) state `|c - c'| ≤ 1/(n+1)` and `|c - c'| ≤ (b-a)/(n+1)`, together with
  `ω_1(f; 1/(n+1))` and `([b-a]+1) ω_1(f; 1/√(n+1))`. Because adjacent knots `j/(n-1)` and
  `(j+1)/(n-1)` are spaced by `1/(n-1)` and `|j/(n-1) - j/n| = j/(n(n-1)) ≤ (n-2)/(n(n-1))`,
  the sharp bounds are `|c - c'| ≤ 2/n` (resp. `2(b-a)/n`) and
  `|U_n^{(M)}(f)(c) - f(c)| ≤ ω_1(f; 2/n)` (resp. `(1 + ⌊b - a⌋₊) ω_1(f; 2/n)`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_00247

open Set Finset

section QuasiconvexTurningPoint

/-- **Definition (Gal)** & **Remark 3.1** (`\label{r3.1}`, quasi-concave case): a continuous
function `f : ℝ → ℝ` is quasi-concave on `[a, b]` (`a ≤ b`) if and only if there exists a turning
point `c ∈ [a, b]` such that `f` is nondecreasing on `[a, c]` and nonincreasing on `[c, b]`. -/
theorem quasiconcaveOn_Icc_iff_exists_turning_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    QuasiconcaveOn ℝ (Set.Icc a b) f ↔
      ∃ c ∈ Set.Icc a b, MonotoneOn f (Set.Icc a c) ∧ AntitoneOn f (Set.Icc c b) := by
  constructor
  · intro hq
    obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf
    refine ⟨c, hc, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyc
      · exact hcmax ⟨hx.1, hx.2.trans hc.2⟩
      · have hcx : 0 < c - x := sub_pos.mpr (lt_of_le_of_lt hxy hyc)
        let t₁ : ℝ := (c - y) / (c - x)
        let t₂ : ℝ := (y - x) / (c - x)
        have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hyc.le) hcx.le
        have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hxy) hcx.le
        have ht12 : t₁ + t₂ = 1 := by
          dsimp [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self hcx.ne']
        have hcomb : t₁ • x + t₂ • c = y := by
          rw [smul_eq_mul, smul_eq_mul]; dsimp [t₁, t₂]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hcx.ne']; ring
        have hmin := (quasiconcaveOn_iff_min_le.mp hq).2 ⟨hx.1, hx.2.trans hc.2⟩ hc ht₁ ht₂ ht12
        rwa [hcomb, min_eq_left (hcmax ⟨hx.1, hx.2.trans hc.2⟩)] at hmin
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hcx
      · exact hcmax ⟨hc.1.trans hy.1, hy.2⟩
      · have hyc : 0 < y - c := sub_pos.mpr (lt_of_lt_of_le hcx hxy)
        let t₁ : ℝ := (y - x) / (y - c)
        let t₂ : ℝ := (x - c) / (y - c)
        have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hxy) hyc.le
        have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hcx.le) hyc.le
        have ht12 : t₁ + t₂ = 1 := by
          dsimp [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self hyc.ne']
        have hcomb : t₁ • c + t₂ • y = x := by
          rw [smul_eq_mul, smul_eq_mul]; dsimp [t₁, t₂]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hyc.ne']; ring
        have hmin := (quasiconcaveOn_iff_min_le.mp hq).2 hc ⟨hc.1.trans hy.1, hy.2⟩ ht₁ ht₂ ht12
        rwa [hcomb, min_eq_right (hcmax ⟨hc.1.trans hy.1, hy.2⟩)] at hmin
  · rintro ⟨c, hc, hinc, hant⟩
    refine quasiconcaveOn_iff_min_le.mpr ⟨convex_Icc a b, ?_⟩
    suffices hle : ∀ ⦃x⦄, x ∈ Set.Icc a b → ∀ ⦃y⦄, y ∈ Set.Icc a b →
        ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 → x ≤ y →
          min (f x) (f y) ≤ f (t₁ • x + t₂ • y) by
      intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
      rcases le_total x y with hxy | hyx
      · exact hle hx hy ht₁ ht₂ ht12 hxy
      · rw [min_comm, add_comm]; exact hle hy hx ht₂ ht₁ (by linarith) hyx
    intro x hx y hy t₁ t₂ ht₁ ht₂ ht12 hxy
    have hxz : x ≤ t₁ • x + t₂ • y := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₁ * x + t₂ * x = x := by linear_combination x * ht12
      linarith [mul_le_mul_of_nonneg_left hxy ht₂]
    have hzy : t₁ • x + t₂ • y ≤ y := by
      rw [smul_eq_mul, smul_eq_mul]
      have h1 : t₁ * y + t₂ * y = y := by linear_combination y * ht12
      linarith [mul_le_mul_of_nonneg_left hxy ht₁]
    rcases le_total (t₁ • x + t₂ • y) c with hzc | hcz
    · exact (min_le_left _ _).trans (hinc ⟨hx.1, hxz.trans hzc⟩ ⟨hx.1.trans hxz, hzc⟩ hxz)
    · exact (min_le_right _ _).trans (hant ⟨hcz, hzy.trans hy.2⟩ ⟨hcz.trans hzy, hy.2⟩ hzy)

/-- **Definition (Gal)** & **Remark 3.1** (`\label{r3.1}`, quasi-convex case): a continuous
function `f : ℝ → ℝ` is quasi-convex on `[a, b]` (`a ≤ b`) if and only if there exists a turning
point `c ∈ [a, b]` such that `f` is nonincreasing on `[a, c]` and nondecreasing on `[c, b]`. -/
theorem quasiconvexOn_Icc_iff_exists_turning_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    QuasiconvexOn ℝ (Set.Icc a b) f ↔
      ∃ c ∈ Set.Icc a b, AntitoneOn f (Set.Icc a c) ∧ MonotoneOn f (Set.Icc c b) := by
  have hdual : QuasiconvexOn ℝ (Set.Icc a b) f ↔ QuasiconcaveOn ℝ (Set.Icc a b) (-f) := by
    rw [quasiconvexOn_iff_le_max, quasiconcaveOn_iff_min_le]
    refine and_congr_right fun _ ↦
      ⟨fun h x hx y hy t₁ t₂ ht₁ ht₂ ht12 ↦ by
        simpa [min_neg_neg] using neg_le_neg (h hx hy ht₁ ht₂ ht12),
      fun h x hx y hy t₁ t₂ ht₁ ht₂ ht12 ↦ by
        have h1 := h hx hy ht₁ ht₂ ht12
        simp only [Pi.neg_apply, min_neg_neg, neg_le_neg_iff] at h1
        exact h1⟩
  rw [hdual, quasiconcaveOn_Icc_iff_exists_turning_point hab hf.neg]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
      fun h x hx y hy hxy ↦ neg_le_neg_iff.mpr (h hx hy hxy)⟩
  · exact ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
      fun h x hx y hy hxy ↦ neg_le_neg_iff.mpr (h hx hy hxy)⟩

end QuasiconvexTurningPoint

section UnimodalHelpers

private lemma div_one_add_le_div_one_add {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    y₁ / (1 + y₁) ≤ y₂ / (1 + y₂) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma baskakovRatio_unit_monotone_of_le {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hjk : j ≤ k) {y₁ y₂ : ℝ} (hy₁ : (j : ℝ) / (n - 1 : ℝ) ≤ y₁) (hy : y₁ ≤ y₂) :
    baskakovRatio 0 1 n k j y₁ ≤ baskakovRatio 0 1 n k j y₂ := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hy₁_nn : 0 ≤ y₁ := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy₁
  have hy₂_nn : 0 ≤ y₂ := hy₁_nn.trans hy
  have hwj₁ : 0 < baskakovWeight 0 1 n j y₁ := baskakovWeight_unit_knot_pos hn hj hy₁
  have hwj₂ : 0 < baskakovWeight 0 1 n j y₂ := baskakovWeight_unit_knot_pos hn hj (hy₁.trans hy)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction s with
  | zero => simp [baskakovRatio_self n j hwj₁.ne', baskakovRatio_self n j hwj₂.ne']
  | succ s ih =>
    rw [show j + (s + 1) = (j + s) + 1 by omega, baskakovRatio_def, baskakovRatio_def,
      baskakovWeight_unit_succ (by omega) (j + s) (by linarith),
      baskakovWeight_unit_succ (by omega) (j + s) (by linarith),
      mul_div_right_comm, mul_div_right_comm, ← baskakovRatio_def, ← baskakovRatio_def]
    have hr₂_nn : 0 ≤ baskakovRatio 0 1 n (j + s) j y₂ :=
      div_nonneg (baskakovWeight_unit_nonneg n (j + s) hy₂_nn) hwj₂.le
    have hfac_le : (((n + (j + s : ℕ) : ℝ) / ((j + s : ℕ) + 1 : ℝ)) * (y₁ / (1 + y₁))) ≤
        (((n + (j + s : ℕ) : ℝ) / ((j + s : ℕ) + 1 : ℝ)) * (y₂ / (1 + y₂))) :=
      mul_le_mul_of_nonneg_left (div_one_add_le_div_one_add hy₁_nn hy) (by positivity)
    exact mul_le_mul (ih (by omega)) hfac_le (by positivity) hr₂_nn

private lemma baskakovRatio_unit_antitone_of_le {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hkj : k ≤ j) {y₁ y₂ : ℝ} (hy₁ : (j : ℝ) / (n - 1 : ℝ) ≤ y₁) (hy : y₁ ≤ y₂) :
    baskakovRatio 0 1 n k j y₂ ≤ baskakovRatio 0 1 n k j y₁ := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hy₁_nn : 0 ≤ y₁ := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy₁
  have hy₂_nn : 0 ≤ y₂ := hy₁_nn.trans hy
  have hwj₁ : 0 < baskakovWeight 0 1 n j y₁ := baskakovWeight_unit_knot_pos hn hj hy₁
  have hwj₂ : 0 < baskakovWeight 0 1 n j y₂ := baskakovWeight_unit_knot_pos hn hj (hy₁.trans hy)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction s with
  | zero => simp [baskakovRatio_self n k hwj₁.ne', baskakovRatio_self n k hwj₂.ne']
  | succ s ih =>
    have hy₁_pos : 0 < y₁ :=
      (div_pos (Nat.cast_pos.mpr (by omega : 0 < k + (s + 1))) hn1).trans_le hy₁
    have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy
    have hys_nn : (((k + s : ℕ) : ℝ) / (n - 1 : ℝ)) ≤ y₁ :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + s)) hn1.le).trans hy₁
    have hwks₁ : 0 < baskakovWeight 0 1 n (k + s) y₁ :=
      baskakovWeight_unit_knot_pos hn (by omega : k + s ≤ n - 2) hys_nn
    have hwks₂ : 0 < baskakovWeight 0 1 n (k + s) y₂ :=
      baskakovWeight_unit_knot_pos hn (by omega : k + s ≤ n - 2) (hys_nn.trans hy)
    have hsplit : ∀ y : ℝ, 0 < y →
        baskakovRatio 0 1 n k (k + (s + 1)) y =
          baskakovRatio 0 1 n k (k + s) y *
            ((((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y / (1 + y)))⁻¹) := by
      intro y _
      rw [show k + (s + 1) = (k + s) + 1 by omega, baskakovRatio_def, baskakovRatio_def,
        baskakovWeight_unit_succ (by omega) (k + s) (by linarith), div_mul_eq_div_div,
        div_eq_mul_inv]
    rw [hsplit y₁ hy₁_pos, hsplit y₂ hy₂_pos]
    have hfac₁_pos : 0 < (((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y₁ / (1 + y₁))) := by
      positivity
    have hfac_le : (((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y₁ / (1 + y₁))) ≤
        (((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y₂ / (1 + y₂))) :=
      mul_le_mul_of_nonneg_left (div_one_add_le_div_one_add hy₁_nn hy) (by positivity)
    have hinv_le : (((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y₂ / (1 + y₂)))⁻¹ ≤
        (((n + (k + s : ℕ) : ℝ) / ((k + s : ℕ) + 1 : ℝ)) * (y₁ / (1 + y₁)))⁻¹ :=
      inv_anti₀ hfac₁_pos hfac_le
    have hr₁_nn : 0 ≤ baskakovRatio 0 1 n k (k + s) y₁ :=
      div_nonneg (baskakovWeight_unit_nonneg n k hy₁_nn) hwks₁.le
    exact mul_le_mul (ih (by omega) (by omega) hys_nn hwks₁ hwks₂) hinv_le (by positivity) hr₁_nn

private lemma monotoneOn_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) (g : ℕ → ℝ → ℝ)
    (t : Set ℝ) (hg : ∀ k ∈ s, MonotoneOn (g k) t) :
    MonotoneOn (fun x ↦ s.sup' hs fun k ↦ g k x) t := fun _ hx y hy hxy ↦
  Finset.sup'_le hs _ fun k hk ↦ (hg k hk hx hy hxy).trans (Finset.le_sup' (fun m ↦ g m y) hk)

private lemma antitoneOn_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) (g : ℕ → ℝ → ℝ)
    (t : Set ℝ) (hg : ∀ k ∈ s, AntitoneOn (g k) t) :
    AntitoneOn (fun x ↦ s.sup' hs fun k ↦ g k x) t := fun x hx _ hy hxy ↦
  Finset.sup'_le hs _ fun k hk ↦ (hg k hk hx hy hxy).trans (Finset.le_sup' (fun m ↦ g m x) hk)

private lemma monotoneOn_Icc_union {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : MonotoneOn g (Set.Icc a b)) (h2 : MonotoneOn g (Set.Icc b c)) :
    MonotoneOn g (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby)
  · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma antitoneOn_Icc_union {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AntitoneOn g (Set.Icc a b)) (h2 : AntitoneOn g (Set.Icc b c)) :
    AntitoneOn g (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
  · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma node_unit_mem_Icc {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩

private lemma knot_subinterval_subset_Icc {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
    have h1 : (j : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hj
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1; linarith
  exact fun _ hx ↦ ⟨(div_nonneg (Nat.cast_nonneg j) hn1.le).trans hx.1,
    hx.2.trans ((div_le_one hn1).mpr hj1)⟩

private lemma exists_knot_index_unit {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j ≤ n - 2, y ∈ Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  let m : ℕ := min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2)
  refine ⟨m, Nat.min_le_right _ _, ?_, ?_⟩
  · exact (div_le_iff₀ hn1).mpr ((Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg hy.1 hn1.le)))
  · refine (le_div_iff₀ hn1).mpr ?_
    rcases le_total ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) with hfl | hfl
    · have : m = ⌊y * ((n : ℝ) - 1)⌋₊ := Nat.min_eq_left hfl
      rw [this]; exact (Nat.lt_floor_add_one _).le
    · have hm_eq : m = n - 2 := Nat.min_eq_right hfl
      have hm_cast : (m : ℝ) + 1 = (n : ℝ) - 1 := by
        rw [hm_eq, Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
      rw [hm_cast]; nlinarith [hy.2]

private lemma truncatedBaskakovMaxProd_unit_monotoneOn_knot (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hfj : ∀ k ≤ j, f ((k : ℝ) / n) ≤ f ((j : ℝ) / n)) :
    MonotoneOn (truncatedBaskakovMaxProd f 0 1 n)
      (Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ))) := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ j ≤ k)
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_mem, le_rfl⟩⟩
  have heq : ∀ x ∈ Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)),
      truncatedBaskakovMaxProd f 0 1 n x =
        S.sup' hS fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) := by
    intro x hx
    rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj (by simpa using hx.1)
      (by simpa using hx.2)]
    simp only [zero_add, sub_zero, one_mul]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · rcases le_total j k with hjk | hkj
      · exact Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
          (Finset.mem_filter.mpr ⟨hk, hjk⟩)
      · have hrat_le1 : baskakovRatio 0 1 n k j x ≤ 1 :=
          baskakovRatio_le_one zero_lt_one hn hj k (by simpa using hx.1) (by simpa using hx.2)
        have hf_nn : 0 ≤ f ((k : ℝ) / n) :=
          hf_nonneg _ (node_unit_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        have hwj : baskakovWeight 0 1 n j x ≠ 0 :=
          (baskakovWeight_unit_knot_pos hn hj hx.1).ne'
        calc
          baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) ≤ 1 * f ((j : ℝ) / n) :=
            mul_le_mul hrat_le1 (hfj k hkj) hf_nn zero_le_one
          _ = baskakovRatio 0 1 n j j x * f ((j : ℝ) / n) := by
            rw [baskakovRatio_self n j hwj, one_mul]
          _ ≤ S.sup' hS fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n) :=
            Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
              (Finset.mem_filter.mpr ⟨hj_mem, le_rfl⟩)
    · exact Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
        (Finset.mem_filter.mp hk).1
  intro x hx y hy hxy
  rw [heq x hx, heq y hy]
  refine monotoneOn_finset_sup' hS (fun k t ↦ baskakovRatio 0 1 n k j t * f ((k : ℝ) / n))
    _ (fun k hk a ha _ _ hab ↦ ?_) hx hy hxy
  obtain ⟨hk_range, hjk⟩ := Finset.mem_filter.mp hk
  have hf_nn : 0 ≤ f ((k : ℝ) / n) :=
    hf_nonneg _ (node_unit_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)))
  exact mul_le_mul_of_nonneg_right (baskakovRatio_unit_monotone_of_le hn hj hjk ha.1 hab) hf_nn

private lemma truncatedBaskakovMaxProd_unit_antitoneOn_knot (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hfj : ∀ k ≤ n, j ≤ k → f ((k : ℝ) / n) ≤ f ((j : ℝ) / n)) :
    AntitoneOn (truncatedBaskakovMaxProd f 0 1 n)
      (Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ))) := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ k ≤ j)
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_mem, le_rfl⟩⟩
  have heq : ∀ x ∈ Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)),
      truncatedBaskakovMaxProd f 0 1 n x =
        S.sup' hS fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) := by
    intro x hx
    rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj (by simpa using hx.1)
      (by simpa using hx.2)]
    simp only [zero_add, sub_zero, one_mul]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · rcases le_total k j with hkj | hjk
      · exact Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
          (Finset.mem_filter.mpr ⟨hk, hkj⟩)
      · have hrat_le1 : baskakovRatio 0 1 n k j x ≤ 1 :=
          baskakovRatio_le_one zero_lt_one hn hj k (by simpa using hx.1) (by simpa using hx.2)
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hf_nn : 0 ≤ f ((k : ℝ) / n) := hf_nonneg _ (node_unit_mem_Icc hn hkn)
        have hwj : baskakovWeight 0 1 n j x ≠ 0 :=
          (baskakovWeight_unit_knot_pos hn hj hx.1).ne'
        calc
          baskakovRatio 0 1 n k j x * f ((k : ℝ) / n) ≤ 1 * f ((j : ℝ) / n) :=
            mul_le_mul hrat_le1 (hfj k hkn hjk) hf_nn zero_le_one
          _ = baskakovRatio 0 1 n j j x * f ((j : ℝ) / n) := by
            rw [baskakovRatio_self n j hwj, one_mul]
          _ ≤ S.sup' hS fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n) :=
            Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
              (Finset.mem_filter.mpr ⟨hj_mem, le_rfl⟩ : j ∈ S)
    · exact Finset.le_sup' (fun m ↦ baskakovRatio 0 1 n m j x * f ((m : ℝ) / n))
        (Finset.mem_filter.mp hk).1
  intro x hx y hy hxy
  rw [heq x hx, heq y hy]
  refine antitoneOn_finset_sup' hS (fun k t ↦ baskakovRatio 0 1 n k j t * f ((k : ℝ) / n))
    _ (fun k hk a ha _ _ hab ↦ ?_) hx hy hxy
  obtain ⟨hk_range, hkj⟩ := Finset.mem_filter.mp hk
  have hf_nn : 0 ≤ f ((k : ℝ) / n) :=
    hf_nonneg _ (node_unit_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)))
  exact mul_le_mul_of_nonneg_right (baskakovRatio_unit_antitone_of_le hn hj hkj ha.1 hab) hf_nn

private lemma truncatedBaskakovMaxProd_unit_monotoneOn_prefix (f : ℝ → ℝ)
    {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 2)
    (hstep : ∀ j ≤ m, MonotoneOn (truncatedBaskakovMaxProd f 0 1 n)
      (Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)))) :
    MonotoneOn (truncatedBaskakovMaxProd f 0 1 n) (Set.Icc 0 (((m : ℝ) + 1) / (n - 1 : ℝ))) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  induction m with
  | zero => simpa using hstep 0 le_rfl
  | succ m ih =>
    have h1 := ih (by omega) fun j hj ↦ hstep j (Nat.le_succ_of_le hj)
    have h2 : MonotoneOn (truncatedBaskakovMaxProd f 0 1 n)
        (Set.Icc (((m : ℝ) + 1) / (n - 1 : ℝ)) ((((m + 1 : ℕ) : ℝ) + 1) / (n - 1 : ℝ))) := by
      simpa [Nat.cast_add, Nat.cast_one] using hstep (m + 1) le_rfl
    exact monotoneOn_Icc_union (div_nonneg (by positivity) hn1.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) hn1.le) h1 h2

private lemma truncatedBaskakovMaxProd_unit_antitoneOn_suffix (f : ℝ → ℝ)
    {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 1)
    (hstep : ∀ j, m ≤ j → j ≤ n - 2 → AntitoneOn (truncatedBaskakovMaxProd f 0 1 n)
      (Set.Icc ((j : ℝ) / (n - 1 : ℝ)) (((j : ℝ) + 1) / (n - 1 : ℝ)))) :
    AntitoneOn (truncatedBaskakovMaxProd f 0 1 n) (Set.Icc ((m : ℝ) / (n - 1 : ℝ)) 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing m with
  | zero =>
    have hm_eq : (m : ℝ) / ((n : ℝ) - 1) = 1 := by
      have hm1 : m = n - 1 := by omega
      rw [hm1, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne']
    rw [hm_eq, Set.Icc_self]; exact subsingleton_singleton.antitoneOn _
  | succ d ih =>
    have h1 : AntitoneOn (truncatedBaskakovMaxProd f 0 1 n)
        (Set.Icc ((m : ℝ) / (n - 1 : ℝ)) (((m + 1 : ℕ) : ℝ) / (n - 1 : ℝ))) := by
      simpa [Nat.cast_add, Nat.cast_one] using hstep m le_rfl (by omega)
    have h2 := ih (by omega) (fun j hj1 hj2 ↦ hstep j (Nat.le_of_succ_le hj1) hj2) (by omega)
    have hm1_le : ((m + 1 : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hn1]
      have : ((m + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n - 1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact antitoneOn_Icc_union
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn1.le) hm1_le h1 h2

end UnimodalHelpers

section UnimodalTheorems

/-- **Theorem 3** (`\label{t3}`, with repaired `2 / n` bounds): if `f : ℝ → ℝ` is continuous and
nonnegative on `[0, 1]`, nondecreasing on `[0, c]`, and nonincreasing on `[c, 1]` for some
`c ∈ [0, 1]`, then for every `n ≥ 2` there exists `c' ∈ [0, 1]` such that
`U_n^{(M)}(f; [0, 1])` is nondecreasing on `[0, c']` and nonincreasing on `[c', 1]`, with
`|c - c'| ≤ 2 / n` and `|U_n^{(M)}(f; [0, 1])(c) - f(c)| ≤ ω_1(f; 2 / n)`. -/
theorem truncatedBaskakovMaxProd_unit_unimodal (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hinc : MonotoneOn f (Set.Icc 0 c)) (hdec : AntitoneOn f (Set.Icc c 1)) :
    ∃ c' ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (truncatedBaskakovMaxProd f 0 1 n) (Set.Icc 0 c') ∧
      AntitoneOn (truncatedBaskakovMaxProd f 0 1 n) (Set.Icc c' 1) ∧
      |c - c'| ≤ 2 / (n : ℝ) ∧
      |truncatedBaskakovMaxProd f 0 1 n c - f c| ≤
        Metric.modulusOfContinuityOn f (Set.Icc 0 1) (2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  let J : Finset ℕ := (Finset.range (n - 1)).filter (fun j ↦ (j : ℝ) / n ≤ c)
  have hJ : J.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hc.1]⟩⟩
  let j₀ : ℕ := J.max' hJ
  have hj₀_mem : j₀ ∈ J := Finset.max'_mem J hJ
  have hj₀_le : j₀ ≤ n - 2 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1; omega
  have hj₀_div : (j₀ : ℝ) / n ≤ c := (Finset.mem_filter.mp hj₀_mem).2
  let c' : ℝ := ((j₀ : ℝ) + 1) / ((n : ℝ) - 1)
  have hc'_mem : c' ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hn1.le, (div_le_one hn1).mpr ?_⟩
    have : (j₀ : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hj₀_le
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at this; linarith
  refine ⟨c', hc'_mem, ?_, ?_, ?_, ?_⟩
  · refine truncatedBaskakovMaxProd_unit_monotoneOn_prefix f hn hj₀_le fun j hj ↦ ?_
    refine truncatedBaskakovMaxProd_unit_monotoneOn_knot f hf_nonneg hn (hj.trans hj₀_le)
      fun k hkj ↦ ?_
    have hk_nn : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hkj_div : (k : ℝ) / n ≤ (j : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hkj) hn_pos.le
    have hj_c : (j : ℝ) / n ≤ c :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hn_pos.le).trans hj₀_div
    exact hinc ⟨hk_nn, hkj_div.trans hj_c⟩ ⟨hk_nn.trans hkj_div, hj_c⟩ hkj_div
  · have hc'_eq : (((j₀ + 1 : ℕ) : ℝ) / ((n : ℝ) - 1)) = c' := by
      dsimp [c']; rw [Nat.cast_add, Nat.cast_one]
    rw [← hc'_eq]
    refine truncatedBaskakovMaxProd_unit_antitoneOn_suffix f hn (by omega : j₀ + 1 ≤ n - 1)
      fun j hj1 hj2 ↦ ?_
    refine truncatedBaskakovMaxProd_unit_antitoneOn_knot f hf_nonneg hn hj2 fun k hkn hjk ↦ ?_
    have hj_not_mem : j ∉ J := fun hmem ↦ by
      have := Finset.le_max' J j hmem; omega
    have hc_lt_j : c < (j : ℝ) / n := by
      by_contra hle; push Not at hle
      exact hj_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    have hjk_div : (j : ℝ) / n ≤ (k : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hn_pos.le
    have hj_le1 : (j : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
    have hk_le1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)
    exact hdec ⟨hc_lt_j.le, hj_le1⟩ ⟨(hc_lt_j.le).trans hjk_div, hk_le1⟩ hjk_div
  · have hc_le_c' : c ≤ c' := by
      rcases lt_or_eq_of_le hj₀_le with hj₀_lt | hj₀_eq
      · have hj1_not_mem : j₀ + 1 ∉ J := fun hmem ↦ by
          have := Finset.le_max' J (j₀ + 1) hmem; omega
        have hc_lt : c < ((j₀ + 1 : ℕ) : ℝ) / n := by
          by_contra hle; push Not at hle
          exact hj1_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
        have hdiv : ((j₀ + 1 : ℕ) : ℝ) / n ≤ c' := by
          rw [Nat.cast_add, Nat.cast_one]
          exact div_le_div_of_nonneg_left (by positivity) hn1 (by linarith)
        exact hc_lt.le.trans hdiv
      · have hc'_one : c' = 1 := by
          dsimp [c']
          rw [hj₀_eq, Nat.cast_sub (by omega), Nat.cast_ofNat, div_eq_one_iff_eq hn1.ne']
          ring
        rw [hc'_one]; exact hc.2
    have hdiff : c' - (j₀ : ℝ) / n ≤ 2 / (n : ℝ) := by
      dsimp [c']
      have hj₀_cast : (j₀ : ℝ) ≤ (n : ℝ) - 2 := by
        have := Nat.cast_le (α := ℝ).mpr hj₀_le
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      rw [div_sub_div _ _ hn1.ne' hn_pos.ne', div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) j₀]
    rw [abs_of_nonpos (sub_nonpos.mpr hc_le_c'), neg_sub]; linarith
  · have hU_le : truncatedBaskakovMaxProd f 0 1 n c ≤ f c := by
      rw [truncatedBaskakovMaxProd_def, div_le_iff₀ (sup'_baskakovWeight_pos zero_lt_one n hc)]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hk_mem := node_unit_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hfk_le : f ((k : ℝ) / n) ≤ f c := by
        rcases le_total ((k : ℝ) / n) c with hkc | hck
        · exact hinc ⟨hk_mem.1, hkc⟩ ⟨hc.1, le_rfl⟩ hkc
        · exact hdec ⟨le_rfl, hc.2⟩ ⟨hck, hk_mem.2⟩ hck
      have hle_mul := mul_le_mul_of_nonneg_left hfk_le (baskakovWeight_nonneg zero_lt_one n k hc)
      have hmul_sup := mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun m ↦ baskakovWeight 0 1 n m c) hk) (hf_nonneg c hc)
      simpa [mul_comm] using hle_mul.trans hmul_sup
    obtain ⟨j_c, hj_c_le, hjc0, hjc1⟩ := exists_knot_index_unit hn hc
    have hjc_mem : j_c ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hU_ge : f ((j_c : ℝ) / n) ≤ truncatedBaskakovMaxProd f 0 1 n c := by
      rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj_c_le (by simpa using hjc0)
        (by simpa using hjc1)]
      simp only [zero_add, sub_zero, one_mul]
      have hwj : baskakovWeight 0 1 n j_c c ≠ 0 :=
        (baskakovWeight_unit_knot_pos hn hj_c_le hjc0).ne'
      calc
        f ((j_c : ℝ) / n) = baskakovRatio 0 1 n j_c j_c c * f ((j_c : ℝ) / n) := by
          rw [baskakovRatio_self n j_c hwj, one_mul]
        _ ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ baskakovRatio 0 1 n k j_c c * f ((k : ℝ) / n)) :=
          Finset.le_sup' (fun k ↦ baskakovRatio 0 1 n k j_c c * f ((k : ℝ) / n)) hjc_mem
    have hdist : dist c ((j_c : ℝ) / n) ≤ 2 / (n : ℝ) := by
      have hlow : (j_c : ℝ) / n ≤ c :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg j_c) hn1 (by linarith)).trans hjc0
      have hhigh : ((j_c : ℝ) + 1) / ((n : ℝ) - 1) - (j_c : ℝ) / n ≤ 2 / (n : ℝ) := by
        have hj_cast : (j_c : ℝ) ≤ (n : ℝ) - 2 := by
          have := Nat.cast_le (α := ℝ).mpr hj_c_le
          rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
        rw [div_sub_div _ _ hn1.ne' hn_pos.ne', div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) j_c]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith
    have hbdd : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
    have hmod := Metric.norm_sub_le_modulusOfContinuityOn hbdd hc
      (node_unit_mem_Icc hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjc_mem))) hdist
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hU_ge.trans hU_le))] at hmod
    rw [abs_of_nonpos (sub_nonpos.mpr hU_le), neg_sub]; linarith

private lemma truncatedBaskakovMaxProd_eq_unit_pullback (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (n : ℕ) (x : ℝ) :
    truncatedBaskakovMaxProd f a b n x =
      truncatedBaskakovMaxProd (fun t ↦ f (a + (b - a) * t)) 0 1 n ((x - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx : x = a + (b - a) * ((x - a) / (b - a)) := by
    rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  conv_lhs => rw [hx]
  exact truncatedBaskakovMaxProd_affine hab.ne n _

private lemma affine_unit_mapsTo {a b : ℝ} (hab : a < b) :
    Set.MapsTo (fun t ↦ a + (b - a) * t) (Set.Icc 0 1) (Set.Icc a b) := fun _ ht ↦
  ⟨by nlinarith [sub_pos.mpr hab, ht.1], by nlinarith [sub_pos.mpr hab, ht.2]⟩

private lemma affine_unit_inv_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩

/-- **Theorem 7** (`\label{t7}`, with repaired bounds): if `a < b`, `f : ℝ → ℝ` is continuous and
nonnegative on `[a, b]`, nondecreasing on `[a, c]`, and nonincreasing on `[c, b]` for some
`c ∈ [a, b]`, then for every `n ≥ 2` there exists `c' ∈ [a, b]` such that
`U_n^{(M)}(f; [a, b])` is nondecreasing on `[a, c']` and nonincreasing on `[c', b]`, with
`|c - c'| ≤ 2 * (b - a) / n` and
`|U_n^{(M)}(f; [a, b])(c) - f(c)| ≤ (1 + ⌊b - a⌋₊) * ω_1(f; 2 / n)_{[a, b]}`. -/
theorem truncatedBaskakovMaxProd_unimodal (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Set.Icc a b)
    (hinc : MonotoneOn f (Set.Icc a c)) (hdec : AntitoneOn f (Set.Icc c b)) :
    ∃ c' ∈ Set.Icc a b,
      MonotoneOn (truncatedBaskakovMaxProd f a b n) (Set.Icc a c') ∧
      AntitoneOn (truncatedBaskakovMaxProd f a b n) (Set.Icc c' b) ∧
      |c - c'| ≤ 2 * (b - a) / (n : ℝ) ∧
      |truncatedBaskakovMaxProd f a b n c - f c| ≤
        (1 + (⌊b - a⌋₊ : ℝ)) * Metric.modulusOfContinuityOn f (Set.Icc a b) (2 / (n : ℝ)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ a + (b - a) * t
  let h : ℝ → ℝ := fun t ↦ f (φ t)
  have hφ_maps := affine_unit_mapsTo hab
  have hφ_mono : Monotone φ := fun _ _ ht ↦ by dsimp [φ]; nlinarith
  let c₁ : ℝ := (c - a) / (b - a)
  have hc_eq : φ c₁ = c := by dsimp [φ, c₁]; rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  have hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1 := affine_unit_inv_mem_Icc hab hc
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hφ_maps
  have hh_inc : MonotoneOn h (Set.Icc 0 c₁) := fun _ ht₁ _ ht₂ ht ↦
    hinc ⟨(hφ_maps ⟨ht₁.1, ht₁.2.trans hc₁.2⟩).1, hc_eq ▸ hφ_mono ht₁.2⟩
      ⟨(hφ_maps ⟨ht₂.1, ht₂.2.trans hc₁.2⟩).1, hc_eq ▸ hφ_mono ht₂.2⟩ (hφ_mono ht)
  have hh_dec : AntitoneOn h (Set.Icc c₁ 1) := fun _ ht₁ _ ht₂ ht ↦
    hdec ⟨hc_eq ▸ hφ_mono ht₁.1, (hφ_maps ⟨hc₁.1.trans ht₁.1, ht₁.2⟩).2⟩
      ⟨hc_eq ▸ hφ_mono ht₂.1, (hφ_maps ⟨hc₁.1.trans ht₂.1, ht₂.2⟩).2⟩ (hφ_mono ht)
  obtain ⟨c₁', hc₁', hU_inc, hU_dec, hc₁_dist, hU_err⟩ :=
    truncatedBaskakovMaxProd_unit_unimodal h (fun _ ht ↦ hf_nonneg _ (hφ_maps ht))
      hh_cont hn hc₁ hh_inc hh_dec
  refine ⟨φ c₁', hφ_maps hc₁', ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hx
    rw [truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₁,
      truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₂]
    refine hU_inc ⟨div_nonneg (sub_nonneg.mpr hx₁.1) hba.le,
        (div_le_iff₀' hba).mpr (by dsimp [φ] at hx₁; linarith [hx₁.2])⟩
      ⟨div_nonneg (sub_nonneg.mpr hx₂.1) hba.le,
        (div_le_iff₀' hba).mpr (by dsimp [φ] at hx₂; linarith [hx₂.2])⟩
      (div_le_div_of_nonneg_right (sub_le_sub_right hx a) hba.le)
  · intro x₁ hx₁ x₂ hx₂ hx
    rw [truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₁,
      truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₂]
    refine hU_dec ⟨(le_div_iff₀' hba).mpr (by dsimp [φ] at hx₁; linarith [hx₁.1]),
        (div_le_one hba).mpr (sub_le_sub_right hx₁.2 a)⟩
      ⟨(le_div_iff₀' hba).mpr (by dsimp [φ] at hx₂; linarith [hx₂.1]),
        (div_le_one hba).mpr (sub_le_sub_right hx₂.2 a)⟩
      (div_le_div_of_nonneg_right (sub_le_sub_right hx a) hba.le)
  · have hdiff : c - φ c₁' = (b - a) * (c₁ - c₁') := by rw [← hc_eq]; dsimp [φ]; ring
    rw [hdiff, abs_mul, abs_of_pos hba]
    calc
      (b - a) * |c₁ - c₁'| ≤ (b - a) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hc₁_dist hba.le
      _ = 2 * (b - a) / (n : ℝ) := by ring
  · have heval : truncatedBaskakovMaxProd f a b n c - f c =
        truncatedBaskakovMaxProd h 0 1 n c₁ - h c₁ := by
      rw [← hc_eq, truncatedBaskakovMaxProd_affine hab.ne]
    have hf_bdd : Bornology.IsBounded (f '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
    have hmod_le : Metric.modulusOfContinuityOn h (Set.Icc 0 1) (2 / (n : ℝ)) ≤
        Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) * (2 / (n : ℝ))) := by
      rw [Metric.modulusOfContinuityOn_le_iff
        (isCompact_Icc.image_of_continuousOn hh_cont).isBounded
        (Metric.modulusOfContinuityOn_nonneg f (Set.Icc a b) _)]
      intro t₁ ht₁ t₂ ht₂ hdist
      have hδ_nn : 0 ≤ 2 / (n : ℝ) := by positivity
      rw [max_eq_right hδ_nn] at hdist
      have hd : dist (φ t₁) (φ t₂) = (b - a) * dist t₁ t₂ := by
        rw [Real.dist_eq, Real.dist_eq, show φ t₁ - φ t₂ = (b - a) * (t₁ - t₂) by dsimp [φ]; ring,
          abs_mul, abs_of_pos hba]
      exact Metric.norm_sub_le_modulusOfContinuityOn hf_bdd (hφ_maps ht₁) (hφ_maps ht₂)
        (hd ▸ mul_le_mul_of_nonneg_left hdist hba.le)
    rw [heval]
    exact hU_err.trans (hmod_le.trans (Metric.modulusOfContinuityOn_mul_le_one_add_floor
      (f := f) (convex_Icc a b) hf_bdd (b - a) (by positivity : 0 < 2 / (n : ℝ))))

end UnimodalTheorems

section ShapePreservationRemark

/-- **Remark** (`main.tex:660-668`, quasi-concavity preservation): if `a < b`, `n ≥ 2`, and
`f : ℝ → ℝ` is continuous, nonnegative, and quasi-concave on `[a, b]`, then
`U_n^{(M)}(f; [a, b])` is quasi-concave on `[a, b]`. -/
theorem quasiconcaveOn_truncatedBaskakovMaxProd (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) (hq : QuasiconcaveOn ℝ (Set.Icc a b) f) :
    QuasiconcaveOn ℝ (Set.Icc a b) (truncatedBaskakovMaxProd f a b n) := by
  obtain ⟨c, hc, hinc, hdec⟩ := (quasiconcaveOn_Icc_iff_exists_turning_point hab.le hf_cont).mp hq
  obtain ⟨c', hc', hinc', hdec', _, _⟩ :=
    truncatedBaskakovMaxProd_unimodal f hab hf_nonneg hf_cont hn hc hinc hdec
  exact (quasiconcaveOn_Icc_iff_exists_turning_point hab.le
    (continuousOn_truncatedBaskakovMaxProd f hab n)).mpr ⟨c', hc', hinc', hdec'⟩

/-- **Remark** (`main.tex:660-668`, monotonicity preservation): if `a < b`, `n ≥ 2`, and
`f : ℝ → ℝ` is nonnegative and nondecreasing on `[a, b]`, then `U_n^{(M)}(f; [a, b])` is
nondecreasing on `[a, b]`. -/
theorem monotoneOn_truncatedBaskakovMaxProd (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    {n : ℕ} (hn : 2 ≤ n) (hmono : MonotoneOn f (Set.Icc a b)) :
    MonotoneOn (truncatedBaskakovMaxProd f a b n) (Set.Icc a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  let h : ℝ → ℝ := fun t ↦ f (a + (b - a) * t)
  have hφ_maps := affine_unit_mapsTo hab
  have hh_mono : MonotoneOn h (Set.Icc 0 1) := fun _ ht₁ _ ht₂ ht ↦
    hmono (hφ_maps ht₁) (hφ_maps ht₂) (by nlinarith)
  have hU_mono : MonotoneOn (truncatedBaskakovMaxProd h 0 1 n) (Set.Icc 0 1) := by
    have hpref := truncatedBaskakovMaxProd_unit_monotoneOn_prefix h hn
      (le_rfl : n - 2 ≤ n - 2) fun j hj ↦
        truncatedBaskakovMaxProd_unit_monotoneOn_knot h (fun _ ht ↦ hf_nonneg _ (hφ_maps ht))
          hn hj fun k hkj ↦ hh_mono (node_unit_mem_Icc hn (by omega))
            (node_unit_mem_Icc hn (by omega))
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkj) hn_pos.le)
    have hend : (((n - 2 : ℕ) : ℝ) + 1) / ((n : ℝ) - 1) = 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat, div_eq_one_iff_eq hn1.ne']; ring
    rwa [hend] at hpref
  intro x₁ hx₁ x₂ hx₂ hx
  rw [truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₁,
    truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₂]
  exact hU_mono (affine_unit_inv_mem_Icc hab hx₁) (affine_unit_inv_mem_Icc hab hx₂)
    (div_le_div_of_nonneg_right (sub_le_sub_right hx a) hba.le)

/-- **Remark** (`main.tex:660-668`, antitonicity preservation): if `a < b`, `n ≥ 2`, and
`f : ℝ → ℝ` is nonnegative and nonincreasing on `[a, b]`, then `U_n^{(M)}(f; [a, b])` is
nonincreasing on `[a, b]`. -/
theorem antitoneOn_truncatedBaskakovMaxProd (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    {n : ℕ} (hn : 2 ≤ n) (hant : AntitoneOn f (Set.Icc a b)) :
    AntitoneOn (truncatedBaskakovMaxProd f a b n) (Set.Icc a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let h : ℝ → ℝ := fun t ↦ f (a + (b - a) * t)
  have hφ_maps := affine_unit_mapsTo hab
  have hh_ant : AntitoneOn h (Set.Icc 0 1) := fun _ ht₁ _ ht₂ ht ↦
    hant (hφ_maps ht₁) (hφ_maps ht₂) (by nlinarith)
  have hU_ant : AntitoneOn (truncatedBaskakovMaxProd h 0 1 n) (Set.Icc 0 1) := by
    have hsuf := truncatedBaskakovMaxProd_unit_antitoneOn_suffix h hn (Nat.zero_le _)
      fun j _ hj2 ↦ truncatedBaskakovMaxProd_unit_antitoneOn_knot h
        (fun _ ht ↦ hf_nonneg _ (hφ_maps ht)) hn hj2 fun k hkn hjk ↦
          hh_ant (node_unit_mem_Icc hn (by omega)) (node_unit_mem_Icc hn hkn)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hn_pos.le)
    simpa using hsuf
  intro x₁ hx₁ x₂ hx₂ hx
  rw [truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₁,
    truncatedBaskakovMaxProd_eq_unit_pullback f hab n x₂]
  exact hU_ant (affine_unit_inv_mem_Icc hab hx₁) (affine_unit_inv_mem_Icc hab hx₂)
    (div_le_div_of_nonneg_right (sub_le_sub_right hx a) hba.le)

private noncomputable def normalizedBaskakovWeightUnit (n k : ℕ) (x : ℝ) : ℝ :=
  baskakovWeight 0 1 n k x /
    ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun m ↦ baskakovWeight 0 1 n m x)

private lemma normalizedBaskakovWeightUnit_eq_ratio {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    {x : ℝ} (hx0 : (j : ℝ) / (n - 1 : ℝ) ≤ x) (hx1 : x ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    normalizedBaskakovWeightUnit n k x = baskakovRatio 0 1 n k j x := by
  rw [normalizedBaskakovWeightUnit, baskakovRatio_def,
    sup'_baskakovWeight_eq zero_lt_one hn hj (by simpa using hx0) (by simpa using hx1)]

private lemma normalizedBaskakovWeightUnit_le_one {n k : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    normalizedBaskakovWeightUnit n k x ≤ 1 := by
  obtain ⟨j, hj, hxj0, hxj1⟩ := exists_knot_index_unit hn hx
  rw [normalizedBaskakovWeightUnit_eq_ratio hn hj hxj0 hxj1]
  exact baskakovRatio_le_one zero_lt_one hn hj k (by simpa using hxj0) (by simpa using hxj1)

private lemma min_one_div_eq_min_div {n k : ℕ} (hn : 2 ≤ n) :
    min (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1)) = ((min k (n - 1) : ℕ) : ℝ) / ((n : ℝ) - 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rcases le_total k (n - 1) with hk | hk
  · rw [Nat.min_eq_left hk]; apply min_eq_right; rw [div_le_one hn1]
    have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  · rw [Nat.min_eq_right hk, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne']
    apply min_eq_left; rw [one_le_div hn1]
    have : ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this

private lemma normalizedBaskakovWeightUnit_monotoneOn {n k : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (normalizedBaskakovWeightUnit n k)
      (Set.Icc 0 (min (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1)))) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [min_one_div_eq_min_div hn]
  have hm_le : min k (n - 1) ≤ n - 1 := Nat.min_le_right _ _
  have hm_k : min k (n - 1) ≤ k := Nat.min_le_left _ _
  generalize min k (n - 1) = m at hm_le hm_k ⊢
  induction m with
  | zero => simp [Set.Icc_self]
  | succ m ih =>
    have h2 : MonotoneOn (normalizedBaskakovWeightUnit n k)
        (Set.Icc ((m : ℝ) / ((n : ℝ) - 1)) (((m + 1 : ℕ) : ℝ) / ((n : ℝ) - 1))) := by
      intro x hx y hy hxy
      have hxj1 : x ≤ ((m : ℝ) + 1) / ((n : ℝ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hx.2
      have hyj1 : y ≤ ((m : ℝ) + 1) / ((n : ℝ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hy.2
      rw [normalizedBaskakovWeightUnit_eq_ratio hn (by omega : m ≤ n - 2) hx.1 hxj1,
        normalizedBaskakovWeightUnit_eq_ratio hn (by omega : m ≤ n - 2) hy.1 hyj1]
      exact baskakovRatio_unit_monotone_of_le hn (by omega : m ≤ n - 2)
        (by omega : m ≤ k) hx.1 hxy
    exact monotoneOn_Icc_union (div_nonneg (Nat.cast_nonneg m) hn1.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn1.le)
      (ih (by omega) (by omega)) h2

private lemma normalizedBaskakovWeightUnit_antitoneOn {n k : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (normalizedBaskakovWeightUnit n k)
      (Set.Icc (min (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1))) 1) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [min_one_div_eq_min_div hn]
  have hm_le : min k (n - 1) ≤ n - 1 := Nat.min_le_right _ _
  have hm_ge : min k (n - 1) < n - 1 → k ≤ min k (n - 1) := fun hlt ↦ by
    rcases le_total k (n - 1) with hk | hk
    · simp [Nat.min_eq_left hk]
    · simp [Nat.min_eq_right hk] at hlt
  generalize min k (n - 1) = m at hm_le hm_ge ⊢
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
  induction d generalizing m with
  | zero =>
    have hm_eq : (m : ℝ) / ((n : ℝ) - 1) = 1 := by
      have hm1 : m = n - 1 := by omega
      rw [hm1, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne']
    rw [hm_eq, Set.Icc_self]; exact subsingleton_singleton.antitoneOn _
  | succ d ih =>
    have h1 : AntitoneOn (normalizedBaskakovWeightUnit n k)
        (Set.Icc ((m : ℝ) / ((n : ℝ) - 1)) (((m + 1 : ℕ) : ℝ) / ((n : ℝ) - 1))) := by
      intro x hx y hy hxy
      have hxj1 : x ≤ ((m : ℝ) + 1) / ((n : ℝ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hx.2
      have hyj1 : y ≤ ((m : ℝ) + 1) / ((n : ℝ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hy.2
      rw [normalizedBaskakovWeightUnit_eq_ratio hn (by omega : m ≤ n - 2) hx.1 hxj1,
        normalizedBaskakovWeightUnit_eq_ratio hn (by omega : m ≤ n - 2) hy.1 hyj1]
      exact baskakovRatio_unit_antitone_of_le hn (by omega : m ≤ n - 2)
        (hm_ge (by omega)) hx.1 hxy
    have hm1_le : ((m + 1 : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hn1]
      have : ((m + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n - 1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact antitoneOn_Icc_union
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn1.le) hm1_le h1
      (ih (m + 1) (by omega) (fun _ ↦ by omega) (by omega))

private lemma truncatedBaskakovMaxProd_unit_eq_sup'_normalized (f : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    truncatedBaskakovMaxProd f 0 1 n x =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
        normalizedBaskakovWeightUnit n k x * f ((k : ℝ) / n) := by
  have hden := sup'_baskakovWeight_pos zero_lt_one n hx
  rw [truncatedBaskakovMaxProd_def]; simp only [zero_add, sub_zero, one_mul]
  refine le_antisymm ((div_le_iff₀ hden).mpr (Finset.sup'_le _ _ fun k hk ↦ ?_))
    (Finset.sup'_le _ _ fun k hk ↦ ?_)
  · have hle := Finset.le_sup' (fun m ↦ normalizedBaskakovWeightUnit n m x * f ((m : ℝ) / n)) hk
    calc
      baskakovWeight 0 1 n k x * f ((k : ℝ) / n) =
          (normalizedBaskakovWeightUnit n k x * f ((k : ℝ) / n)) *
            ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun m ↦
              baskakovWeight 0 1 n m x) := by
        rw [normalizedBaskakovWeightUnit, div_mul_eq_mul_div, div_mul_cancel₀ _ hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hden.le
  · rw [normalizedBaskakovWeightUnit, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun m ↦ baskakovWeight 0 1 n m x * f ((m : ℝ) / n)) hk) hden.le

private lemma node_le_truncatedBaskakovMaxProd_unit (f : ℝ → ℝ) {n j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) {x : ℝ}
    (hx0 : (j : ℝ) / (n - 1 : ℝ) ≤ x) (hx1 : x ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    f ((j : ℝ) / n) ≤ truncatedBaskakovMaxProd f 0 1 n x := by
  rw [truncatedBaskakovMaxProd_eq_sup'_ratio f zero_lt_one hn hj (by simpa using hx0)
    (by simpa using hx1)]
  simp only [zero_add, sub_zero, one_mul]
  have hwj : baskakovWeight 0 1 n j x ≠ 0 := (baskakovWeight_unit_knot_pos hn hj hx0).ne'
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  calc
    f ((j : ℝ) / n) = baskakovRatio 0 1 n j j x * f ((j : ℝ) / n) := by
      rw [baskakovRatio_self n j hwj, one_mul]
    _ ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n)) :=
      Finset.le_sup' (fun k ↦ baskakovRatio 0 1 n k j x * f ((k : ℝ) / n)) hj_mem

private lemma quasiconvex_node_le_max {f : ℝ → ℝ} {c₁ : ℝ}
    (hant : AntitoneOn f (Set.Icc 0 c₁)) (hinc : MonotoneOn f (Set.Icc c₁ 1))
    {n jx k jy : ℕ} (hn : 2 ≤ n) (hjx : jx ≤ k) (hkjy : k ≤ jy) (hjy : jy ≤ n) :
    f ((k : ℝ) / n) ≤ max (f ((jx : ℝ) / n)) (f ((jy : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases le_total ((k : ℝ) / n) c₁ with hkc | hck
  · have hdiv : (jx : ℝ) / n ≤ (k : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hjx) hn_pos.le
    have hjx_nn : 0 ≤ (jx : ℝ) / n := div_nonneg (Nat.cast_nonneg jx) hn_pos.le
    exact (hant ⟨hjx_nn, hdiv.trans hkc⟩ ⟨hjx_nn.trans hdiv, hkc⟩ hdiv).trans (le_max_left _ _)
  · have hdiv : (k : ℝ) / n ≤ (jy : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hkjy) hn_pos.le
    have hk_le1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hkjy.trans hjy))
    have hjy_le1 : (jy : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hjy)
    exact (hinc ⟨hck, hk_le1⟩ ⟨hck.trans hdiv, hjy_le1⟩ hdiv).trans (le_max_right _ _)

private lemma truncatedBaskakovMaxProd_unit_quasiconvex (f : ℝ → ℝ)
    (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {n : ℕ} (hn : 2 ≤ n) {c₁ : ℝ}
    (hant : AntitoneOn f (Set.Icc 0 c₁)) (hinc : MonotoneOn f (Set.Icc c₁ 1)) :
    QuasiconvexOn ℝ (Set.Icc (0 : ℝ) 1) (truncatedBaskakovMaxProd f 0 1 n) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  refine quasiconvexOn_iff_le_max.mpr ⟨convex_Icc 0 1, ?_⟩
  suffices hle : ∀ ⦃x⦄, x ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃y⦄, y ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 → x ≤ y →
        truncatedBaskakovMaxProd f 0 1 n (t₁ • x + t₂ • y) ≤
          max (truncatedBaskakovMaxProd f 0 1 n x) (truncatedBaskakovMaxProd f 0 1 n y) by
    intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
    rcases le_total x y with hxy | hyx
    · exact hle hx hy ht₁ ht₂ ht12 hxy
    · rw [max_comm, add_comm]; exact hle hy hx ht₂ ht₁ (by linarith) hyx
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht12 hxy
  let z : ℝ := t₁ • x + t₂ • y
  have hxz : x ≤ z := by
    dsimp [z]; have h1 : t₁ * x + t₂ * x = x := by linear_combination x * ht12
    linarith [mul_le_mul_of_nonneg_left hxy ht₂]
  have hzy : z ≤ y := by
    dsimp [z]; have h1 : t₁ * y + t₂ * y = y := by linear_combination y * ht12
    linarith [mul_le_mul_of_nonneg_left hxy ht₁]
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  rw [truncatedBaskakovMaxProd_unit_eq_sup'_normalized f n hz]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk_nn : 0 ≤ f ((k : ℝ) / n) := hf_nonneg _ (node_unit_mem_Icc hn hkn)
  have hterm_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      normalizedBaskakovWeightUnit n k u * f ((k : ℝ) / n) ≤
        truncatedBaskakovMaxProd f 0 1 n u := by
    intro u hu; rw [truncatedBaskakovMaxProd_unit_eq_sup'_normalized f n hu]
    exact Finset.le_sup' (fun m ↦ normalizedBaskakovWeightUnit n m u * f ((m : ℝ) / n)) hk
  let ξ : ℝ := min (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1))
  rcases le_total (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1)) with h1k | hk1
  · have hξ_one : min (1 : ℝ) ((k : ℝ) / ((n : ℝ) - 1)) = 1 := min_eq_left h1k
    have hmono := normalizedBaskakovWeightUnit_monotoneOn (n := n) (k := k) hn
      ⟨hz.1, by change z ≤ min 1 _; rw [hξ_one]; exact hz.2⟩
      ⟨hy.1, by change y ≤ min 1 _; rw [hξ_one]; exact hy.2⟩ hzy
    exact (mul_le_mul_of_nonneg_right hmono hfk_nn).trans
      ((hterm_le y hy).trans (le_max_right _ _))
  · have hξ_eq : ξ = (k : ℝ) / ((n : ℝ) - 1) := min_eq_right hk1
    rcases le_total z ξ with hzξ | hξz
    · rcases le_or_gt y ξ with hyξ | hξy
      · have hmono := normalizedBaskakovWeightUnit_monotoneOn (n := n) (k := k) hn
          ⟨hz.1, hzξ⟩ ⟨hy.1, hyξ⟩ hzy
        exact (mul_le_mul_of_nonneg_right hmono hfk_nn).trans
          ((hterm_le y hy).trans (le_max_right _ _))
      · obtain ⟨jx, hjx, hjx0, hjx1⟩ := exists_knot_index_unit hn hx
        obtain ⟨jy, hjy, hjy0, hjy1⟩ := exists_knot_index_unit hn hy
        have hjxk : jx ≤ k := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn1).mp
          (by rw [← hξ_eq]; exact hjx0.trans (hxz.trans hzξ)))
        have hkjy : k ≤ jy := by
          have hcast : (k : ℝ) < ((jy + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact (div_lt_div_iff_of_pos_right hn1).mp
              (by rw [← hξ_eq]; exact lt_of_lt_of_le hξy hjy1)
          exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcast)
        calc
          normalizedBaskakovWeightUnit n k z * f ((k : ℝ) / n) ≤ 1 * f ((k : ℝ) / n) :=
            mul_le_mul_of_nonneg_right (normalizedBaskakovWeightUnit_le_one hn hz) hfk_nn
          _ ≤ max (f ((jx : ℝ) / n)) (f ((jy : ℝ) / n)) := by
            rw [one_mul]; exact quasiconvex_node_le_max hant hinc hn hjxk hkjy (by omega)
          _ ≤ max (truncatedBaskakovMaxProd f 0 1 n x) (truncatedBaskakovMaxProd f 0 1 n y) :=
            max_le_max (node_le_truncatedBaskakovMaxProd_unit f hn hjx hjx0 hjx1)
              (node_le_truncatedBaskakovMaxProd_unit f hn hjy hjy0 hjy1)
    · rcases le_total ξ x with hξx | hxξ
      · have hant_w := normalizedBaskakovWeightUnit_antitoneOn (n := n) (k := k) hn
          ⟨hξx, hx.2⟩ ⟨hξz, hz.2⟩ hxz
        exact (mul_le_mul_of_nonneg_right hant_w hfk_nn).trans
          ((hterm_le x hx).trans (le_max_left _ _))
      · obtain ⟨jx, hjx, hjx0, hjx1⟩ := exists_knot_index_unit hn hx
        obtain ⟨jy, hjy, hjy0, hjy1⟩ := exists_knot_index_unit hn hy
        have hjxk : jx ≤ k := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn1).mp
          (by rw [← hξ_eq]; exact hjx0.trans hxξ))
        have hkjy1 : k ≤ jy + 1 := by
          have hcast : (k : ℝ) ≤ ((jy + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact (div_le_div_iff_of_pos_right hn1).mp
              (by rw [← hξ_eq]; exact hξz.trans (hzy.trans hjy1))
          exact Nat.cast_le.mp hcast
        rcases lt_or_eq_of_le hkjy1 with hkjy_lt | rfl
        · calc
            normalizedBaskakovWeightUnit n k z * f ((k : ℝ) / n) ≤ 1 * f ((k : ℝ) / n) :=
              mul_le_mul_of_nonneg_right (normalizedBaskakovWeightUnit_le_one hn hz) hfk_nn
            _ ≤ max (f ((jx : ℝ) / n)) (f ((jy : ℝ) / n)) := by
              rw [one_mul]
              exact quasiconvex_node_le_max hant hinc hn hjxk
                (Nat.lt_succ_iff.mp hkjy_lt) (by omega)
            _ ≤ max (truncatedBaskakovMaxProd f 0 1 n x) (truncatedBaskakovMaxProd f 0 1 n y) :=
              max_le_max (node_le_truncatedBaskakovMaxProd_unit f hn hjx hjx0 hjx1)
                (node_le_truncatedBaskakovMaxProd_unit f hn hjy hjy0 hjy1)
        · have hzy_eq : z = y := by
            have hy_le_ξ : y ≤ ξ := by rw [hξ_eq]; simpa [Nat.cast_add, Nat.cast_one] using hjy1
            linarith
          rw [hzy_eq]; exact (hterm_le y hy).trans (le_max_right _ _)

/-- **Remark** (`main.tex:660-668`, quasi-convexity preservation): if `a < b`, `n ≥ 2`, and
`f : ℝ → ℝ` is continuous, nonnegative, and quasi-convex on `[a, b]`, then
`U_n^{(M)}(f; [a, b])` is quasi-convex on `[a, b]`. -/
theorem quasiconvexOn_truncatedBaskakovMaxProd (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    {n : ℕ} (hn : 2 ≤ n) (hq : QuasiconvexOn ℝ (Set.Icc a b) f) :
    QuasiconvexOn ℝ (Set.Icc a b) (truncatedBaskakovMaxProd f a b n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨c, hc, hant, hinc⟩ := (quasiconvexOn_Icc_iff_exists_turning_point hab.le hf_cont).mp hq
  let φ : ℝ → ℝ := fun t ↦ a + (b - a) * t
  let h : ℝ → ℝ := fun t ↦ f (φ t)
  have hφ_maps := affine_unit_mapsTo hab
  have hφ_mono : Monotone φ := fun _ _ ht ↦ by dsimp [φ]; nlinarith
  let c₁ : ℝ := (c - a) / (b - a)
  have hc_eq : φ c₁ = c := by dsimp [φ, c₁]; rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  have hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1 := affine_unit_inv_mem_Icc hab hc
  have hh_ant : AntitoneOn h (Set.Icc 0 c₁) := fun _ ht₁ _ ht₂ ht ↦
    hant ⟨(hφ_maps ⟨ht₁.1, ht₁.2.trans hc₁.2⟩).1, hc_eq ▸ hφ_mono ht₁.2⟩
      ⟨(hφ_maps ⟨ht₂.1, ht₂.2.trans hc₁.2⟩).1, hc_eq ▸ hφ_mono ht₂.2⟩ (hφ_mono ht)
  have hh_inc : MonotoneOn h (Set.Icc c₁ 1) := fun _ ht₁ _ ht₂ ht ↦
    hinc ⟨hc_eq ▸ hφ_mono ht₁.1, (hφ_maps ⟨hc₁.1.trans ht₁.1, ht₁.2⟩).2⟩
      ⟨hc_eq ▸ hφ_mono ht₂.1, (hφ_maps ⟨hc₁.1.trans ht₂.1, ht₂.2⟩).2⟩ (hφ_mono ht)
  have hU_qconv := truncatedBaskakovMaxProd_unit_quasiconvex h
    (fun _ ht ↦ hf_nonneg _ (hφ_maps ht)) hn hh_ant hh_inc
  refine quasiconvexOn_iff_le_max.mpr ⟨convex_Icc a b, ?_⟩
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
  let y₁ : ℝ := (x - a) / (b - a)
  let y₂ : ℝ := (y - a) / (b - a)
  have hx_eq : φ y₁ = x := by dsimp [φ, y₁]; rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  have hy_eq : φ y₂ = y := by dsimp [φ, y₂]; rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  have hcomb : t₁ • x + t₂ • y = φ (t₁ • y₁ + t₂ • y₂) := by
    rw [← hx_eq, ← hy_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp [φ]; linear_combination a * ht12
  rw [hcomb, ← hx_eq, ← hy_eq, truncatedBaskakovMaxProd_affine hab.ne,
    truncatedBaskakovMaxProd_affine hab.ne, truncatedBaskakovMaxProd_affine hab.ne]
  exact (quasiconvexOn_iff_le_max.mp hU_qconv).2 (affine_unit_inv_mem_Icc hab hx)
    (affine_unit_inv_mem_Icc hab hy) ht₁ ht₂ ht12

end ShapePreservationRemark

end Papers.arxiv_2312_00247
