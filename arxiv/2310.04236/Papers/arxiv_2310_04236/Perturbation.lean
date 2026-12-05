module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.Basic
import Mathlib.Tactic.Linarith

/-!
# General-Position Shear Perturbation (Section 3.4)

Formalization of Section 3.4 of Berendsohn, Kozma, and Opler: shearing
`(x, y) ↦ (x + ε y, y + ε x)` for sufficiently small `ε > 0` places any finite planar point set
`P` into general position, preserves strict coordinate inequalities, and transfers avoidance of a
`k`-permutation `π` to avoidance of the uniform inflation of `π` by `k` copies of `21`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- Shear perturbation `(x, y) ↦ (x + ε * y, y + ε * x)` used in Section 3.4 to place any finite
point set into general position. -/
def perturbPoint (ε : ℝ) (p : Point2) : Point2 :=
  mkPoint2 (xCoord p + ε * yCoord p) (yCoord p + ε * xCoord p)

@[simp]
theorem xCoord_perturbPoint (ε : ℝ) (p : Point2) :
    xCoord (perturbPoint ε p) = xCoord p + ε * yCoord p := rfl

@[simp]
theorem yCoord_perturbPoint (ε : ℝ) (p : Point2) :
    yCoord (perturbPoint ε p) = yCoord p + ε * xCoord p := rfl

/-- `IsSmallPerturbation P ε` holds when `0 < ε` and `ε` is strictly smaller than the ratio of
every nonzero coordinate difference to the opposite coordinate difference in `P`. -/
def IsSmallPerturbation (P : Finset Point2) (ε : ℝ) : Prop :=
  0 < ε ∧
  ∀ p ∈ P, ∀ q ∈ P,
    (xCoord p ≠ xCoord q → ε * |yCoord p - yCoord q| < |xCoord p - xCoord q|) ∧
    (yCoord p ≠ yCoord q → ε * |xCoord p - xCoord q| < |yCoord p - yCoord q|)

/-- For every finite planar point set `P`, there exists a sufficiently small positive shear
parameter `ε > 0` satisfying `IsSmallPerturbation P ε`. -/
theorem exists_smallPerturbation (P : Finset Point2) :
    ∃ ε : ℝ, IsSmallPerturbation P ε := by
  classical
  let pairs := P ×ˢ P
  let ratio : (Point2 → ℝ) → (Point2 → ℝ) → Finset ℝ := fun f g ↦
    (pairs.filter fun pq ↦ f pq.1 ≠ f pq.2).image
      fun pq ↦ |f pq.1 - f pq.2| / (|g pq.1 - g pq.2| + 1)
  let cands : Finset ℝ := insert 1 (ratio xCoord yCoord ∪ ratio yCoord xCoord)
  have hcands_ne : cands.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := cands.inf' hcands_ne id / 2
  have hinf_pos : 0 < cands.inf' hcands_ne id := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hr' with hx | hy
      · rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hpq).2)) (by positivity)
      · rcases Finset.mem_image.mp hy with ⟨pq, hpq, rfl⟩
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hpq).2)) (by positivity)
  have hbound : ∀ {f g : Point2 → ℝ} {p q : Point2},
      |f p - f q| / (|g p - g q| + 1) ∈ cands → ε * |g p - g q| < |f p - f q| := by
    intro f g p q hmem
    have hle : cands.inf' hcands_ne id ≤ |f p - f q| / (|g p - g q| + 1) := Finset.inf'_le id hmem
    have hden : 0 < |g p - g q| + 1 := by positivity
    have hε_lt : ε < |f p - f q| / (|g p - g q| + 1) := by dsimp only [ε]; linarith
    have hmul := (lt_div_iff₀ hden).mp hε_lt
    dsimp only [ε] at hmul ⊢
    nlinarith [half_pos hinf_pos, abs_nonneg (g p - g q)]
  refine ⟨ε, half_pos hinf_pos, fun p hp q hq ↦ ⟨fun hxne ↦ hbound ?_, fun hyne ↦ hbound ?_⟩⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hp hq, hxne⟩, rfl⟩)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hp hq, hyne⟩, rfl⟩)))

/-- Under a small perturbation `ε`, strict `x`-inequalities between points of `P` are preserved. -/
theorem perturbPoint_xCoord_lt {P : Finset Point2} {ε : ℝ} (hε : IsSmallPerturbation P ε)
    {p q : Point2} (hp : p ∈ P) (hq : q ∈ P) (hx : xCoord p < xCoord q) :
    xCoord (perturbPoint ε p) < xCoord (perturbPoint ε q) := by
  have hbound := (hε.2 p hp q hq).1 (ne_of_lt hx)
  rw [abs_of_neg (sub_neg.mpr hx), neg_sub] at hbound
  have hy_abs := mul_le_mul_of_nonneg_left (le_abs_self (yCoord p - yCoord q)) (le_of_lt hε.1)
  simp only [xCoord_perturbPoint]; linarith

/-- Under a small perturbation `ε`, strict `y`-inequalities between points of `P` are preserved. -/
theorem perturbPoint_yCoord_lt {P : Finset Point2} {ε : ℝ} (hε : IsSmallPerturbation P ε)
    {p q : Point2} (hp : p ∈ P) (hq : q ∈ P) (hy : yCoord p < yCoord q) :
    yCoord (perturbPoint ε p) < yCoord (perturbPoint ε q) := by
  have hbound := (hε.2 p hp q hq).2 (ne_of_lt hy)
  rw [abs_of_neg (sub_neg.mpr hy), neg_sub] at hbound
  have hx_abs := mul_le_mul_of_nonneg_left (le_abs_self (xCoord p - xCoord q)) (le_of_lt hε.1)
  simp only [yCoord_perturbPoint]; linarith

/-- Under a small perturbation `ε`, `P.image (perturbPoint ε)` is in general position
(Section 3.4). -/
theorem inGeneralPosition_image_perturbPoint {P : Finset Point2} {ε : ℝ}
    (hε : IsSmallPerturbation P ε) :
    InGeneralPosition (P.image (perturbPoint ε)) := by
  intro p' hp' q' hq' hpq'
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := fun h ↦ hpq' (by rw [h])
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (xCoord p) (xCoord q) with hlt | heq | hgt
    · exact ne_of_lt (perturbPoint_xCoord_lt hε hp hq hlt)
    · have hyne : yCoord p ≠ yCoord q := fun hy ↦ hpq (point2_ext heq hy)
      simp only [xCoord_perturbPoint, heq, ne_eq, add_right_inj, mul_eq_mul_left_iff]
      exact fun h ↦ absurd (h.resolve_right (ne_of_gt hε.1)) hyne
    · exact ne_of_gt (perturbPoint_xCoord_lt hε hq hp hgt)
  · rcases lt_trichotomy (yCoord p) (yCoord q) with hlt | heq | hgt
    · exact ne_of_lt (perturbPoint_yCoord_lt hε hp hq hlt)
    · have hxne : xCoord p ≠ xCoord q := fun hx ↦ hpq (point2_ext hx heq)
      simp only [yCoord_perturbPoint, heq, ne_eq, add_right_inj, mul_eq_mul_left_iff]
      exact fun h ↦ absurd (h.resolve_right (ne_of_gt hε.1)) hxne
    · exact ne_of_gt (perturbPoint_yCoord_lt hε hq hp hgt)

private theorem permUniformInflation_apply_sigma {k r : ℕ}
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin r)) (i : Fin k) (a : Fin r) :
    (permUniformInflation π ρ
      ((finCongr (show ∑ _ : Fin k, r = k * r by simp [Finset.sum_const]))
        (sigmaFinEquiv (fun _ : Fin k ↦ r) ⟨i, a⟩))).val =
    (permInflation π (fun _ ↦ r) (fun _ ↦ ρ)
      (sigmaFinEquiv (fun _ : Fin k ↦ r) ⟨i, a⟩)).val := rfl

private theorem blockOffset_apply {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    blockOffset m i = ∑ j ∈ Finset.Iio i, m j := rfl

private theorem revPerm_apply (k : ℕ) (c : Fin k) :
    revPerm k c = Fin.revPerm c := rfl

private theorem permUniformInflation_rev2_lt_iff {k : ℕ} (π : Equiv.Perm (Fin k))
    (i j : Fin k) (a b : Fin 2) :
    permUniformInflation π (revPerm 2)
        ((finCongr (show ∑ _ : Fin k, 2 = k * 2 by simp [Finset.sum_const]))
          (sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨i, a⟩)) <
      permUniformInflation π (revPerm 2)
        ((finCongr (show ∑ _ : Fin k, 2 = k * 2 by simp [Finset.sum_const]))
          (sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨j, b⟩)) ↔
      π i < π j ∨ (i = j ∧ b < a) := by
  have hval : ∀ (r : Fin k) (c : Fin 2),
      (permUniformInflation π (revPerm 2)
        ((finCongr (show ∑ _ : Fin k, 2 = k * 2 by simp [Finset.sum_const]))
          (sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨r, c⟩))).val =
      blockOffset (fun _ : Fin k ↦ (2 : ℕ)) (π r) + (revPerm 2 c).val := by
    intro r c
    rw [permUniformInflation_apply_sigma]
    exact permInflation_apply_sigma π (fun _ ↦ 2) (fun _ ↦ revPerm 2) r c
  rw [Fin.lt_def, hval i a, hval j b]
  have hblk : ∀ r : Fin k, blockOffset (fun _ : Fin k ↦ (2 : ℕ)) r = 2 * r.val := fun r ↦ by
    rw [blockOffset_apply]
    simp only [Finset.sum_const, Fin.card_Iio, smul_eq_mul, Nat.mul_comm]
  rw [hblk (π i), hblk (π j), revPerm_apply, revPerm_apply]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h
    by_cases hij : π i = π j
    · right; refine ⟨π.injective hij, ?_⟩; rw [hij] at h; omega
    · left; rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hlt
      · have : (π j).val + 1 ≤ (π i).val := hgt; omega
  · rintro (hlt | ⟨rfl, hba⟩)
    · have : (π i).val + 1 ≤ (π j).val := hlt; omega
    · omega

/-- **Pattern-Avoidance Transfer Under Perturbation (`sec3.4`)**: If `P` avoids a `k`-permutation
`π`, then for every small perturbation `ε`, `P.image (perturbPoint ε)` avoids the uniform
inflation of `π` by `k` copies of `21` (`revPerm 2`). -/
theorem avoids_inflation_image_perturbPoint {k : ℕ} (π : Equiv.Perm (Fin k))
    {P : Finset Point2} {ε : ℝ} (hε : IsSmallPerturbation P ε)
    (hav : PointSetAvoidsPattern P π) :
    PointSetAvoidsPattern (P.image (perturbPoint ε)) (permUniformInflation π (revPerm 2)) := by
  classical
  rintro ⟨g, hgP, hgx, hgy⟩
  choose f hfP hfg using fun idx ↦ Finset.mem_image.mp (hgP idx)
  have hx_le : ∀ {u v : Fin (k * 2)},
      xCoord (g u) < xCoord (g v) → xCoord (f u) ≤ xCoord (f v) := by
    intro u v hlt; by_contra hgt; push Not at hgt
    have h1 := perturbPoint_xCoord_lt hε (hfP v) (hfP u) hgt; rw [hfg v, hfg u] at h1; linarith
  have hy_le : ∀ {u v : Fin (k * 2)},
      yCoord (g u) < yCoord (g v) → yCoord (f u) ≤ yCoord (f v) := by
    intro u v hlt; by_contra hgt; push Not at hgt
    have h1 := perturbPoint_yCoord_lt hε (hfP v) (hfP u) hgt; rw [hfg v, hfg u] at h1; linarith
  let idxOf : Fin k → Fin 2 → Fin (k * 2) := fun i a ↦
    (finCongr (show ∑ _ : Fin k, 2 = k * 2 by simp [Finset.sum_const]))
      (sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨i, a⟩)
  have hidx_lt : ∀ (i j : Fin k) (a b : Fin 2),
      idxOf i a < idxOf j b ↔ i < j ∨ (i = j ∧ a < b) := by
    intro i j a b
    have hlt_eq : idxOf i a < idxOf j b ↔
        sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨i, a⟩ < sigmaFinEquiv (fun _ : Fin k ↦ 2) ⟨j, b⟩ := by
      simp only [idxOf, finCongr_apply, Fin.lt_def, Fin.val_cast]
    rw [hlt_eq, sigmaFinEquiv_lt_iff]; rfl
  have hblock_xy : ∀ i : Fin k,
      xCoord (f (idxOf i 0)) < xCoord (f (idxOf i 1)) ∧
      yCoord (f (idxOf i 1)) < yCoord (f (idxOf i 0)) := by
    intro i
    have hgx01 := hgx _ _ ((hidx_lt i i 0 1).mpr (Or.inr ⟨rfl, by decide⟩))
    have hgy10 := (hgy _ _).mpr
      ((permUniformInflation_rev2_lt_iff π i i 1 0).mpr (Or.inr ⟨rfl, by decide⟩))
    have hfx_le := hx_le hgx01
    have hfy_le := hy_le hgy10
    refine ⟨lt_of_le_of_ne hfx_le (fun hxeq ↦ ?_), lt_of_le_of_ne hfy_le (fun hyeq ↦ ?_)⟩
    · rw [← hfg (idxOf i 0), ← hfg (idxOf i 1)] at hgx01
      simp only [xCoord_perturbPoint] at hgx01
      nlinarith [hε.1, hfy_le]
    · rw [← hfg (idxOf i 1), ← hfg (idxOf i 0)] at hgy10
      simp only [yCoord_perturbPoint] at hgy10
      nlinarith [hε.1, hfx_le]
  apply hav
  refine ⟨fun i ↦ f (idxOf i 0), fun i ↦ hfP (idxOf i 0), fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · exact lt_of_lt_of_le (hblock_xy i).1 (hx_le (hgx _ _ ((hidx_lt i j 1 0).mpr (Or.inl hij))))
  · refine ⟨fun hyij ↦ ?_, fun hpij ↦ ?_⟩
    · by_contra hpi; push Not at hpi
      rcases eq_or_lt_of_le hpi with heq | hgt
      · rw [π.injective heq] at hyij; exact lt_irrefl _ hyij
      · have hgy_ji := (hgy _ _).mpr
          ((permUniformInflation_rev2_lt_iff π j i 0 1).mpr (Or.inl hgt))
        linarith [hy_le hgy_ji, (hblock_xy i).2]
    · have hgy_ij := (hgy _ _).mpr ((permUniformInflation_rev2_lt_iff π i j 0 1).mpr (Or.inl hpij))
      linarith [hy_le hgy_ij, (hblock_xy j).2]

end Papers.arxiv_2310_04236
