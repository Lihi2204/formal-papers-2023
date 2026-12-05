module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.Intersections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Structure of Reachable Regions (Lemmas 4.1–4.2 and Claims 3–4)

This module proves the core geometric theorems of Sections 3 and 4 of Geva–Katz–Mitchell–Packer
(`arXiv:2302.06776`, `main.tex`), including the exact two-half-plane
characterization of `Δ_a`, Lemma 4.1, Lemma 4.2, and unified linear-algebraic proofs of Claim 3
and Claim 4 that also bound every intermediate merge accumulator in Stage I.

## Main results

* `convex_PT`, `convex_psi`: Convexity of `PT(a, c)` and `ψ(a, c_a, c_j)` for convex `a`.
* `deltaRegion_eq_union_halfPlanes`: Exact two-half-plane characterization of `Δ_a`.
* `psi_subset_deltaRegion`, `deltaRegion_add_ray_subset`: Inclusion of single-turn regions
  (`main.tex:485-486`) and invariance under `{c_{a-1}, c_a, c_{a+1}}` (`main.tex:519`).
* `lemma4_1_opp_first_turn_dichotomy` and `ProblemInstance.lemma4_1_opp_first_turn_redundant`:
  Lemma 4.1 (`main.tex:426-429`, ).
* `lemma4_2_two_turn_covers_plane` and `ProblemInstance.lemma4_2`: Lemma 4.2
  (`main.tex:479-482`, ).
* `claim3_intervalList_bound`: Claim 3 (`main.tex:230-233`, ), holding for
  the full `+1` union and every intermediate merge subset.
* `convex_compl_delta_union_psi`, `seg_subset_deltaRegion_of_not_parallel`,
  `ProblemInstance.reachableSet_minLinkDist_eq_full_of_parallel`, and `claim4_intervalList_bound`:
  Claim 4 (`main.tex:541-544`, ), holding for the full `+2` union and every
  intermediate merge subset.
-/

public section

namespace Papers.arxiv_2302_06776

variable {C : OrientationSet}

/-! ### Convexity of `PT` and `ψ` -/

/-- `PT a c` is convex whenever `a` is convex. -/
public theorem convex_PT {a : Set Plane} (ha : Convex ℝ a) (c : Plane) : Convex ℝ (PT a c) := by
  intro q₁ hq₁ q₂ hq₂ α β hα hβ hsum
  obtain ⟨p₁, hp₁, t₁, ht₁, rfl⟩ := mem_PT_iff.1 hq₁
  obtain ⟨p₂, hp₂, t₂, ht₂, rfl⟩ := mem_PT_iff.1 hq₂
  refine mem_PT_iff.2 ⟨α • p₁ + β • p₂, ha hp₁ hp₂ hα hβ hsum, α * t₁ + β * t₂,
    add_nonneg (mul_nonneg hα ht₁) (mul_nonneg hβ ht₂), ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `psi a c_a c_j` is convex whenever `a` is convex. -/
public theorem convex_psi {a : Set Plane} (ha : Convex ℝ a) (c_a c_j : Plane) :
    Convex ℝ (psi a c_a c_j) := by
  have hEq : psi a c_a c_j = PT (PT a c_a) c_j := by
    ext r; simp only [mem_psi_iff, mem_PT_iff]
    constructor
    · rintro ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩
      exact ⟨p + t₁ • c_a, ⟨p, hp, t₁, ht1, rfl⟩, t₂, ht2, rfl⟩
    · rintro ⟨q, ⟨p, hp, t₁, ht1, rfl⟩, t₂, ht2, rfl⟩
      exact ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩
  rw [hEq]
  exact convex_PT (convex_PT ha c_a) c_j

/-- Every `SubInterval` has a convex point set on `e`. -/
public theorem SubInterval.convex_toSet (e : OrientedSegment C) (iv : SubInterval e.len) :
    Convex ℝ (iv.toSet e) := by
  rw [iv.toSet_eq_segment e]
  exact convex_segment (e.point iv.lo) (e.point iv.hi)

/-! ### Exact two-half-plane characterization of `Δ_a` -/

/-- For `c ∈ C.dirs`, `det2 c (C.cwNext (-c)) > 0`. -/
public theorem det2_self_cwNext_neg_pos {c : Plane} (hc : c ∈ C.dirs) :
    0 < det2 c (C.cwNext (-c)) := by
  rw [C.cwNext_neg hc, det2_neg_right]
  linarith [C.det2_cwNext_neg hc]

/-- For `c ∈ C.dirs`, `det2 c (C.cwPrev (-c)) < 0`. -/
public theorem det2_self_cwPrev_neg_neg {c : Plane} (hc : c ∈ C.dirs) :
    det2 c (C.cwPrev (-c)) < 0 := by
  rw [C.cwPrev_neg hc, det2_neg_right]
  linarith [C.det2_cwPrev_pos hc]

/-- For `c ∈ C.dirs`, `det2 (C.cwPrev (-c)) (C.cwNext (-c)) ≤ 0`. -/
public theorem det2_cwPrev_neg_cwNext_neg_le_zero {c : Plane} (hc : c ∈ C.dirs) :
    det2 (C.cwPrev (-c)) (C.cwNext (-c)) ≤ 0 := by
  rw [C.cwNext_neg hc, det2_neg_right]
  linarith [(C.det2_delta_invariance hc (Or.inr (Or.inr rfl))).2]

/-- **Exact two-half-plane characterization of `Δ_a`**:
for any `c_a ∈ C.dirs` and `a : Set Plane`, `q ∈ Δ_a` iff there exists `p ∈ a` with
`det2 (cwNext (-c_a)) (q - p) ≤ 0 ∨ 0 ≤ det2 (cwPrev (-c_a)) (q - p)`. -/
public theorem deltaRegion_eq_union_halfPlanes {a : Set Plane} {c_a q : Plane}
    (hca : c_a ∈ C.dirs) :
    q ∈ deltaRegion C a c_a ↔
      ∃ p ∈ a, det2 (C.cwNext (-c_a)) (q - p) ≤ 0 ∨ 0 ≤ det2 (C.cwPrev (-c_a)) (q - p) := by
  let cL := C.cwNext (-c_a)
  let cR := C.cwPrev (-c_a)
  have hposL : 0 < det2 c_a cL := det2_self_cwNext_neg_pos hca
  have hnegR : det2 c_a cR < 0 := det2_self_cwPrev_neg_neg hca
  have hRL : det2 cR cL ≤ 0 := det2_cwPrev_neg_cwNext_neg_le_zero hca
  have hneL : det2 c_a cL ≠ 0 := ne_of_gt hposL
  have hneR : det2 c_a cR ≠ 0 := ne_of_lt hnegR
  rw [mem_deltaRegion_iff, mem_psi_iff, mem_psi_iff]
  constructor
  · rintro (⟨p, hp, t₁, t₂, ht1, _, rfl⟩ | ⟨p, hp, t₁, t₂, ht1, _, rfl⟩)
    · refine ⟨p, hp, Or.inl ?_⟩
      have hsub : p + t₁ • c_a + t₂ • cL - p = t₁ • c_a + t₂ • cL := by abel
      rw [hsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
        det2_antisymm cL c_a]
      nlinarith
    · refine ⟨p, hp, Or.inr ?_⟩
      have hsub : p + t₁ • c_a + t₂ • cR - p = t₁ • c_a + t₂ • cR := by abel
      rw [hsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
        det2_antisymm cR c_a]
      nlinarith
  · rintro ⟨p, hp, hL | hR⟩
    · by_cases hca_sign : 0 ≤ det2 c_a (q - p)
      · left
        have hcr := cramer_plane hneL (q - p)
        let t₁ := det2 (q - p) cL / det2 c_a cL
        let t₂ := det2 c_a (q - p) / det2 c_a cL
        have ht1 : 0 ≤ t₁ := by
          dsimp only [t₁]; rw [det2_antisymm (q - p) cL]
          exact div_nonneg (by linarith) (le_of_lt hposL)
        have ht2 : 0 ≤ t₂ := div_nonneg hca_sign (le_of_lt hposL)
        refine ⟨p, hp, t₁, t₂, ht1, ht2, ?_⟩
        calc q = p + (q - p) := by abel
          _ = p + (t₁ • c_a + t₂ • cL) := by rw [hcr]
          _ = p + t₁ • c_a + t₂ • cL := by abel
      · right
        have hca_neg : det2 c_a (q - p) < 0 := lt_of_not_ge hca_sign
        have hR_ge : 0 ≤ det2 cR (q - p) := by
          have hcR_eq := cramer_plane hneL cR
          let lam := det2 cR cL / det2 c_a cL
          let mu := det2 c_a cR / det2 c_a cL
          have hlam : lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg hRL (le_of_lt hposL)
          have hmu : mu < 0 := div_neg_of_neg_of_pos hnegR hposL
          have hdet : det2 cR (q - p) = lam * det2 c_a (q - p) + mu * det2 cL (q - p) := by
            conv_lhs => rw [hcR_eq]
            rw [det2_add_left, det2_smul_left, det2_smul_left]
          rw [hdet]
          nlinarith
        have hcr := cramer_plane hneR (q - p)
        let t₁ := det2 (q - p) cR / det2 c_a cR
        let t₂ := det2 c_a (q - p) / det2 c_a cR
        have ht1 : 0 ≤ t₁ := by
          dsimp only [t₁]; rw [det2_antisymm (q - p) cR]
          exact div_nonneg_of_nonpos (by linarith) (le_of_lt hnegR)
        have ht2 : 0 ≤ t₂ := div_nonneg_of_nonpos (le_of_lt hca_neg) (le_of_lt hnegR)
        refine ⟨p, hp, t₁, t₂, ht1, ht2, ?_⟩
        calc q = p + (q - p) := by abel
          _ = p + (t₁ • c_a + t₂ • cR) := by rw [hcr]
          _ = p + t₁ • c_a + t₂ • cR := by abel
    · by_cases hca_sign : det2 c_a (q - p) ≤ 0
      · right
        have hcr := cramer_plane hneR (q - p)
        let t₁ := det2 (q - p) cR / det2 c_a cR
        let t₂ := det2 c_a (q - p) / det2 c_a cR
        have ht1 : 0 ≤ t₁ := by
          dsimp only [t₁]; rw [det2_antisymm (q - p) cR]
          exact div_nonneg_of_nonpos (by linarith) (le_of_lt hnegR)
        have ht2 : 0 ≤ t₂ := div_nonneg_of_nonpos hca_sign (le_of_lt hnegR)
        refine ⟨p, hp, t₁, t₂, ht1, ht2, ?_⟩
        calc q = p + (q - p) := by abel
          _ = p + (t₁ • c_a + t₂ • cR) := by rw [hcr]
          _ = p + t₁ • c_a + t₂ • cR := by abel
      · left
        have hca_pos : 0 < det2 c_a (q - p) := lt_of_not_ge hca_sign
        have hL_le : det2 cL (q - p) ≤ 0 := by
          have hcL_eq := cramer_plane hneR cL
          let lam := det2 cL cR / det2 c_a cR
          let mu := det2 c_a cL / det2 c_a cR
          have hlam : lam ≤ 0 := by
            dsimp only [lam]; rw [det2_antisymm cL cR]
            exact div_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hnegR)
          have hmu : mu < 0 := div_neg_of_pos_of_neg hposL hnegR
          have hdet : det2 cL (q - p) = lam * det2 c_a (q - p) + mu * det2 cR (q - p) := by
            conv_lhs => rw [hcL_eq]
            rw [det2_add_left, det2_smul_left, det2_smul_left]
          rw [hdet]
          nlinarith
        have hcr := cramer_plane hneL (q - p)
        let t₁ := det2 (q - p) cL / det2 c_a cL
        let t₂ := det2 c_a (q - p) / det2 c_a cL
        have ht1 : 0 ≤ t₁ := by
          dsimp only [t₁]; rw [det2_antisymm (q - p) cL]
          exact div_nonneg (by linarith) (le_of_lt hposL)
        have ht2 : 0 ≤ t₂ := div_nonneg (le_of_lt hca_pos) (le_of_lt hposL)
        refine ⟨p, hp, t₁, t₂, ht1, ht2, ?_⟩
        calc q = p + (q - p) := by abel
          _ = p + (t₁ • c_a + t₂ • cL) := by rw [hcr]
          _ = p + t₁ • c_a + t₂ • cL := by abel

/-- For every orientation `c ∈ C.dirs` with `c ≠ -c_a`, `ψ(a, c_a, c) ⊆ Δ_a`
(`main.tex:485-486`). -/
public theorem psi_subset_deltaRegion {a : Set Plane} {c_a c : Plane}
    (hca : c_a ∈ C.dirs) (hc : c ∈ C.dirs) (hne : c ≠ -c_a) :
    psi a c_a c ⊆ deltaRegion C a c_a := by
  intro q hq
  obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hq
  rw [deltaRegion_eq_union_halfPlanes hca]
  have hsub : p + t₁ • c_a + t₂ • c - p = t₁ • c_a + t₂ • c := by abel
  rcases lt_trichotomy (det2 c_a c) 0 with hlt | heq | hgt
  · refine ⟨p, hp, Or.inr ?_⟩
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right]
    have h1 := C.det2_cwPrev_neg_ge_zero hca hc (Or.inl hlt)
    have h2 : 0 < det2 (C.cwPrev (-c_a)) c_a := by
      rw [det2_antisymm]; linarith [det2_self_cwPrev_neg_neg hca]
    nlinarith
  · have hceq : c = c_a :=
      (eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c_a hca) (C.unit_mem c hc) heq).resolve_right hne
    refine ⟨p, hp, Or.inl ?_⟩
    rw [hsub, hceq, det2_add_right, det2_smul_right, det2_smul_right]
    have h2 : det2 (C.cwNext (-c_a)) c_a < 0 := by
      rw [det2_antisymm]; linarith [det2_self_cwNext_neg_pos hca]
    nlinarith
  · refine ⟨p, hp, Or.inl ?_⟩
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right]
    have h1 := C.det2_cwNext_neg_le_zero hca hc (Or.inl hgt)
    have h2 : det2 (C.cwNext (-c_a)) c_a < 0 := by
      rw [det2_antisymm]; linarith [det2_self_cwNext_neg_pos hca]
    nlinarith

/-- Invariance of `Δ_a` under extending in any adjacent orientation `c_j ∈ {c_{a-1}, c_a, c_{a+1}}`
(`main.tex:519`). -/
public theorem deltaRegion_add_ray_subset {a : Set Plane} {c_a c_j q : Plane}
    (hca : c_a ∈ C.dirs) (hadj : c_j = C.cwPrev c_a ∨ c_j = c_a ∨ c_j = C.cwNext c_a)
    (hq : q ∈ deltaRegion C a c_a) {t : ℝ} (ht : 0 ≤ t) :
    q + t • c_j ∈ deltaRegion C a c_a := by
  obtain ⟨p, hp, hLR⟩ := (deltaRegion_eq_union_halfPlanes hca).1 hq
  have ⟨hinvL, hinvR⟩ := C.det2_delta_invariance hca hadj
  have hsub : q + t • c_j - p = (q - p) + t • c_j := by abel
  rw [deltaRegion_eq_union_halfPlanes hca]
  rcases hLR with hL | hR
  · refine ⟨p, hp, Or.inl ?_⟩
    rw [hsub, det2_add_right, det2_smul_right]; nlinarith
  · refine ⟨p, hp, Or.inr ?_⟩
    rw [hsub, det2_add_right, det2_smul_right]; nlinarith

/-- The complement of `Δ_a` is convex in `Plane`. -/
public theorem convex_compl_deltaRegion {a : Set Plane} {c_a : Plane} (hca : c_a ∈ C.dirs) :
    Convex ℝ (deltaRegion C a c_a)ᶜ := by
  intro p hp q hq α β hα hβ hsum hr
  simp only [Set.mem_compl_iff, deltaRegion_eq_union_halfPlanes hca, not_exists, not_and, not_or,
    not_le] at hp hq
  obtain ⟨x₀, hx₀, hL | hR⟩ := (deltaRegion_eq_union_halfPlanes hca).1 hr
  · have hsub : α • p + β • q - x₀ = α • (p - x₀) + β • (q - x₀) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination x₀.ofLp i * hsum
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right] at hL
    have hpL := (hp x₀ hx₀).1
    have hqL := (hq x₀ hx₀).1
    rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith
  · have hsub : α • p + β • q - x₀ = α • (p - x₀) + β • (q - x₀) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination x₀.ofLp i * hsum
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right] at hR
    have hpR := (hp x₀ hx₀).2
    have hqR := (hq x₀ hx₀).2
    rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith

/-! ### Lemma 4.2 (`main.tex:479-482`) -/

/-- **Lemma 4.2 (geometric form)** (`main.tex:479-482`, ):
for any nonempty `a`, orientation `c_a ∈ C`, point `p ∈ Plane`, and orientation
`c_j ∉ {c_{a-1}, c_a, c_{a+1}}`, there exists a first-turn orientation `c ∈ C \ {-c_a}` and a
point `q ∈ ψ(a, c_a, c) ⊆ Δ_a` such that `p ∈ Ray(q, c_j)`. -/
public theorem lemma4_2_two_turn_covers_plane {a : Set Plane} (ha : a.Nonempty)
    {c_a c_j : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (h1 : c_j ≠ C.cwPrev c_a) (h2 : c_j ≠ c_a) (h3 : c_j ≠ C.cwNext c_a) (p : Plane) :
    ∃ c ∈ C.dirs, c ≠ -c_a ∧ ∃ q ∈ psi a c_a c, p ∈ Ray q c_j := by
  obtain ⟨p₀, hp₀⟩ := ha
  have hstrict := C.det2_delta_strict_of_not_adj hca hcj h1 h2 h3
  have hq_in : ∃ t : ℝ, 0 ≤ t ∧ p + t • (-c_j) ∈ deltaRegion C a c_a := by
    rcases hstrict with hL | hR
    · have hpos : 0 < -det2 (C.cwNext (-c_a)) (-c_j) := by linarith
      let t := max 0 (det2 (C.cwNext (-c_a)) (p - p₀) / (-det2 (C.cwNext (-c_a)) (-c_j)))
      refine ⟨t, le_max_left _ _, (deltaRegion_eq_union_halfPlanes hca).2 ⟨p₀, hp₀, Or.inl ?_⟩⟩
      have hsub : p + t • (-c_j) - p₀ = (p - p₀) + t • (-c_j) := by abel
      rw [hsub, det2_add_right, det2_smul_right]
      have ht_ge : det2 (C.cwNext (-c_a)) (p - p₀) / (-det2 (C.cwNext (-c_a)) (-c_j)) ≤ t :=
        le_max_right _ _
      have hmul := (div_le_iff₀ hpos).1 ht_ge
      linarith
    · let t := max 0 ((-det2 (C.cwPrev (-c_a)) (p - p₀)) / det2 (C.cwPrev (-c_a)) (-c_j))
      refine ⟨t, le_max_left _ _, (deltaRegion_eq_union_halfPlanes hca).2 ⟨p₀, hp₀, Or.inr ?_⟩⟩
      have hsub : p + t • (-c_j) - p₀ = (p - p₀) + t • (-c_j) := by abel
      rw [hsub, det2_add_right, det2_smul_right]
      have ht_ge : (-det2 (C.cwPrev (-c_a)) (p - p₀)) / det2 (C.cwPrev (-c_a)) (-c_j) ≤ t :=
        le_max_right _ _
      have hmul := (div_le_iff₀ hR).1 ht_ge
      linarith
  obtain ⟨t, ht, hq_del⟩ := hq_in
  have hp_ray : p ∈ Ray (p + t • (-c_j)) c_j :=
    mem_Ray_iff.2 ⟨t, ht, by simp [smul_neg]⟩
  rcases (mem_deltaRegion_iff).1 hq_del with hqL | hqR
  · refine ⟨C.cwNext (-c_a), C.cwNext_mem _, ?_, p + t • (-c_j), hqL, hp_ray⟩
    intro heq
    have := C.det2_cwNext_neg (C.neg_mem c_a hca)
    rw [heq, det2_self] at this; linarith
  · refine ⟨C.cwPrev (-c_a), C.cwPrev_mem _, ?_, p + t • (-c_j), hqR, hp_ray⟩
    intro heq
    have := C.det2_cwPrev_pos (C.neg_mem c_a hca)
    rw [heq, det2_self] at this; linarith

/-- **Lemma 4.2 (path form on `ProblemInstance`)** (`main.tex:479-482`, ):
if `p₀ ∈ e_i` is reachable in `l(e_i)` links ending in `c_a` (`0 ≤ i ≤ n`) and
`c_j ∉ {c_{a-1}, c_a, c_{a+1}}`, then every point `p ∈ e_{i+1}` is reachable in `l(e_i) + 2` links
visiting `e_1, ..., e_{i+1}` and ending in `c_j`. -/
public theorem ProblemInstance.lemma4_2 {n : ℕ} (inst : ProblemInstance C n)
    {i : ℕ} (hi : i ≤ n) {c_a c_j : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (h1 : c_j ≠ C.cwPrev c_a) (h2 : c_j ≠ c_a) (h3 : c_j ≠ C.cwNext c_a)
    {p₀ : Plane} (hp₀ : inst.ReachableIn i (by omega) (inst.minLinkDist i (by omega)) p₀ c_a)
    {p : Plane} (hp : p ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) (inst.minLinkDist i (by omega) + 2) p c_j := by
  obtain ⟨π, hstart, hend, hlen, hvis, hne_π, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp₀
  obtain ⟨c, hc, hc_ne, q, hq_psi, hp_ray⟩ :=
    lemma4_2_two_turn_covers_plane (a := {p₀}) (Set.singleton_nonempty p₀) hca hcj h1 h2 h3 p
  obtain ⟨p₁, hp₁, t₁, t₂, ht1, ht2, hq_eq⟩ := mem_psi_iff.1 hq_psi
  have hp1_eq : p₁ = p₀ := Set.mem_singleton_iff.1 hp₁
  subst p₁
  obtain ⟨t₃, ht3, hp_eq⟩ := mem_Ray_iff.1 hp_ray
  have hpi_extend : ∀ (l₁ l₂ : Link C),
      (π.pushLink ⟨c_a, t₁, hca, ht1⟩).lastDir (π.pushLink_links_ne_nil _) ≠ l₁.dir →
      l₁.dir ≠ l₂.dir →
      l₂.dir = c_j →
      p = p₀ + t₁ • c_a + l₁.len • l₁.dir + l₂.len • l₂.dir →
      inst.ReachableIn (i + 1) (by omega) (inst.minLinkDist i (by omega) + 2) p c_j := by
    intro l₁ l₂ hne1 hne2 hl2dir hp_sum
    let l0 : Link C := ⟨c_a, t₁, hca, ht1⟩
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l₁
    let π2 := π1.pushLink l₂
    have hlen0 : π0.length = π.length := π.pushLink_length_of_eq l0 hne_π hlast
    have hlen1 : π1.length = π0.length + 1 :=
      π0.pushLink_length_of_ne l₁ (π.pushLink_links_ne_nil l0) hne1
    have hlen2 : π2.length = π1.length + 1 :=
      π1.pushLink_length_of_ne l₂ (π0.pushLink_links_ne_nil l₁)
        (by rw [π0.pushLink_lastDir l₁]; exact hne2)
    have hvis_prev : π2.VisitsInOrder (inst.prefixSegs i (by omega)) :=
      π1.pushLink_visitsInOrder l₂ _ (π0.pushLink_visitsInOrder l₁ _
        (π.pushLink_visitsInOrder l0 _ hvis))
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis_prev
    have hend2 : π2.endpoint = p := by
      simp only [π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, hp_sum]
    rw [inst.reachableIn_iff]
    refine ⟨π2, by simp only [π2, π1, π0, COrientedPath.pushLink_start, hstart], hend2,
      by omega, (COrientedPath.visitsInOrder_iff _ _).2 ?_, π1.pushLink_links_ne_nil l₂,
      by rw [π1.pushLink_lastDir l₂, hl2dir]⟩
    refine ⟨fun j ↦ if hj : j.1 < i then pos ⟨j.1, hj⟩ else π2.endPos, ?_, ?_⟩
    · intro j₁ j₂ hj
      dsimp only; split_ifs with hj1 hj2 hj2
      · exact hm ⟨j₁.1, hj1⟩ ⟨j₂.1, hj2⟩ hj
      · exact COrientedPath.PathPos.le_endPos _
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · exact COrientedPath.PathPos.le_refl _
    · intro j
      dsimp only; split_ifs with hj
      · have hseg : inst.prefixSegs (i + 1) (by omega) j =
            inst.prefixSegs i (by omega) ⟨j.1, hj⟩ := by
          rw [inst.prefixSegs_apply, inst.prefixSegs_apply]
        rw [hseg]; exact hmem ⟨j.1, hj⟩
      · rw [COrientedPath.evalPos_endPos, hend2]
        have hseg : inst.prefixSegs (i + 1) (by omega) j = inst.extSeg ⟨i + 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg]; exact hp
  by_cases hca_eq : c = c_a
  · -- Then `p = p₀ + (t₁ + t₂) • c_a + t₃ • c_j`, so pick an intermediate zero-length turn `w`.
    have hex_w : ∃ w ∈ C.dirs, w ≠ c_a ∧ w ≠ c_j := by
      classical
      have hcard : 2 < C.dirs.card := by
        have h4 : 4 ≤ C.dirs.card := C.four_le_card; omega
      have hpos : 0 < ((C.dirs.erase c_a).erase c_j).card := by
        have h1' : C.dirs.card - 1 ≤ (C.dirs.erase c_a).card := Finset.pred_card_le_card_erase
        have h2' : (C.dirs.erase c_a).card - 1 ≤ ((C.dirs.erase c_a).erase c_j).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
      exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
    obtain ⟨w, hw, hw_ca, hw_cj⟩ := hex_w
    let l0 : Link C := ⟨c_a, t₁ + t₂, hca, add_nonneg ht1 ht2⟩
    let l1 : Link C := ⟨w, 0, hw, le_rfl⟩
    let l2 : Link C := ⟨c_j, t₃, hcj, ht3⟩
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2
    have hlen0 : π0.length = π.length := π.pushLink_length_of_eq l0 hne_π hlast
    have hlen1 : π1.length = π0.length + 1 :=
      π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
        (by rw [π.pushLink_lastDir l0]; exact hw_ca.symm)
    have hlen2 : π2.length = π1.length + 1 :=
      π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
        (by rw [π0.pushLink_lastDir l1]; exact hw_cj)
    have hend2 : π2.endpoint = p := by
      simp only [π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1, l2,
        zero_smul, add_zero, add_smul, hp_eq, hq_eq, hca_eq, add_assoc]
    have hvis_prev : π2.VisitsInOrder (inst.prefixSegs i (by omega)) :=
      π1.pushLink_visitsInOrder l2 _ (π0.pushLink_visitsInOrder l1 _
        (π.pushLink_visitsInOrder l0 _ hvis))
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis_prev
    rw [inst.reachableIn_iff]
    refine ⟨π2, by simp only [π2, π1, π0, COrientedPath.pushLink_start, hstart], hend2,
      by omega, (COrientedPath.visitsInOrder_iff _ _).2 ?_, π1.pushLink_links_ne_nil l2,
      π1.pushLink_lastDir l2⟩
    refine ⟨fun j ↦ if hj : j.1 < i then pos ⟨j.1, hj⟩ else π2.endPos, ?_, ?_⟩
    · intro j₁ j₂ hj
      dsimp only; split_ifs with hj1 hj2 hj2
      · exact hm ⟨j₁.1, hj1⟩ ⟨j₂.1, hj2⟩ hj
      · exact COrientedPath.PathPos.le_endPos _
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · exact COrientedPath.PathPos.le_refl _
    · intro j
      dsimp only; split_ifs with hj
      · have hseg : inst.prefixSegs (i + 1) (by omega) j =
            inst.prefixSegs i (by omega) ⟨j.1, hj⟩ := by
          rw [inst.prefixSegs_apply, inst.prefixSegs_apply]
        rw [hseg]; exact hmem ⟨j.1, hj⟩
      · rw [COrientedPath.evalPos_endPos, hend2]
        have hseg : inst.prefixSegs (i + 1) (by omega) j = inst.extSeg ⟨i + 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg]; exact hp
  · by_cases hcj_eq : c = c_j
    · -- `p = p₀ + t₁ • c_a + (t₂ + t₃) • c_j`: insert a zero-length intermediate turn `w`.
      have hex_w : ∃ w ∈ C.dirs, w ≠ c_a ∧ w ≠ c_j := by
        classical
        have hcard : 2 < C.dirs.card := by
          have h4 : 4 ≤ C.dirs.card := C.four_le_card; omega
        have hpos : 0 < ((C.dirs.erase c_a).erase c_j).card := by
          have h1' : C.dirs.card - 1 ≤ (C.dirs.erase c_a).card := Finset.pred_card_le_card_erase
          have h2' : (C.dirs.erase c_a).card - 1 ≤ ((C.dirs.erase c_a).erase c_j).card :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
        exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
      obtain ⟨w, hw, hw_ca, hw_cj⟩ := hex_w
      exact hpi_extend ⟨w, 0, hw, le_rfl⟩ ⟨c_j, t₂ + t₃, hcj, add_nonneg ht2 ht3⟩
        (by rw [π.pushLink_lastDir]; exact hw_ca.symm) hw_cj rfl
        (by simp [hp_eq, hq_eq, hcj_eq, add_smul, add_assoc])
    · exact hpi_extend ⟨c, t₂, hc, ht2⟩ ⟨c_j, t₃, hcj, ht3⟩
        (by rw [π.pushLink_lastDir]; exact Ne.symm hca_eq) hcj_eq rfl
        (by rw [hp_eq, hq_eq])

/-! ### Lemma 4.1 (`main.tex:426-429`) -/

/-- **Lemma 4.1 (geometric dichotomy)** (`main.tex:426-429`, ):
any point `r = p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j` (`p₀ ∈ a`, `t₃ ≥ 0`) reached by
passing through `a` along `c_a`, turning back in `-c_a`, and turning in `c_j` satisfies EITHER
`r ∈ ψ(a, c_a, c_j)` (when `t₂ ≤ t₁`, eliminating the reverse link) OR `r ∈ ψ(a, -c_a, c_j)`
(when `t₁ ≤ t₂`, subsumed by `ψ(b, -c_a, c_j)` for `b ∈ I^+(e_i, -c_a)` with `a ⊆ b`). -/
public theorem lemma4_1_opp_first_turn_dichotomy {a : Set Plane} {c_a c_j p₀ : Plane}
    (hp₀ : p₀ ∈ a) {t₁ t₂ t₃ : ℝ} (ht3 : 0 ≤ t₃) :
    p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j ∈ psi a c_a c_j ∨
    p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j ∈ psi a (-c_a) c_j := by
  by_cases hle : t₂ ≤ t₁
  · left
    refine mem_psi_iff.2 ⟨p₀, hp₀, t₁ - t₂, t₃, by linarith, ht3, ?_⟩
    simp only [smul_neg, sub_smul]; abel
  · right
    refine mem_psi_iff.2 ⟨p₀, hp₀, t₂ - t₁, t₃, by linarith, ht3, ?_⟩
    simp only [smul_neg, sub_smul]; abel

/-- **Lemma 4.1 (on `ProblemInstance`)** (`main.tex:426-429`, ):
any point `r ∈ e_{i+1}` reached by passing through `p₀ ∈ e_i` (reachable in `l(e_i)` links ending
in `c_a`), turning in `-c_a`, and then turning in `c_j` is EITHER already reachable in at most
`l(e_i) + 1` links ending in `c_j` (hence suboptimal whenever `l(e_{i+1}) > l(e_i)`, and already
captured by `I(e_{i+1}) ∪ I^+(e_{i+1})`) OR already lies in
`ψ(reachableSet i (l(e_i) + 1) (-c_a), -c_a, c_j)` (already computed from `I^+(e_i, -c_a)`). -/
public theorem ProblemInstance.lemma4_1_opp_first_turn_redundant {n : ℕ}
    (inst : ProblemInstance C n) {i : ℕ} (hi : i ≤ n)
    {c_a c_j p₀ : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hp₀ : p₀ ∈ inst.reachableSet i (by omega) (inst.minLinkDist i (by omega)) c_a)
    {t₁ t₂ t₃ : ℝ} (ht3 : 0 ≤ t₃)
    (hr_e : p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    (∃ k ≤ inst.minLinkDist i (by omega) + 1,
      inst.ReachableIn (i + 1) (by omega) k (p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j) c_j) ∨
    p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j ∈
      psi (inst.reachableSet i (by omega) (inst.minLinkDist i (by omega) + 1) (-c_a))
        (-c_a) c_j := by
  rcases lemma4_1_opp_first_turn_dichotomy (a := {p₀}) (Set.mem_singleton p₀) (t₁ := t₁)
    (t₂ := t₂) ht3 with h1 | h2
  · left
    obtain ⟨_, hreach⟩ := (inst.mem_reachableSet_iff _ _ _ _ _).1 hp₀
    obtain ⟨π, hstart, hend, hlen, hvis, hne_π, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hreach
    obtain ⟨p₁, hp₁, s₁, s₂, hs1, hs2, hreq⟩ := mem_psi_iff.1 h1
    have hp1_eq : p₁ = p₀ := Set.mem_singleton_iff.1 hp₁
    subst p₁
    let l0 : Link C := ⟨c_a, s₁, hca, hs1⟩
    let l1 : Link C := ⟨c_j, s₂, hcj, hs2⟩
    let π' := (π.pushLink l0).pushLink l1
    have hlen0 : (π.pushLink l0).length = π.length := π.pushLink_length_of_eq l0 hne_π hlast
    have hlen' : π'.length ≤ inst.minLinkDist i (by omega) + 1 := by
      have := (π.pushLink l0).pushLink_length_le l1
      change π'.length ≤ (π.pushLink l0).length + 1 at this
      omega
    have hend' : π'.endpoint = p₀ + t₁ • c_a + t₂ • (-c_a) + t₃ • c_j := by
      simp only [π', COrientedPath.pushLink_endpoint, hend, l0, l1]
      exact hreq.symm
    have hvis_prev : π'.VisitsInOrder (inst.prefixSegs i (by omega)) :=
      (π.pushLink l0).pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis)
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis_prev
    refine ⟨π'.length, hlen', (inst.reachableIn_iff _ _ _ _ _).2 ⟨π',
      by simp only [π', COrientedPath.pushLink_start, hstart], hend', rfl,
      (COrientedPath.visitsInOrder_iff _ _).2 ?_, (π.pushLink l0).pushLink_links_ne_nil l1,
      (π.pushLink l0).pushLink_lastDir l1⟩⟩
    refine ⟨fun j ↦ if hj : j.1 < i then pos ⟨j.1, hj⟩ else π'.endPos, ?_, ?_⟩
    · intro j₁ j₂ hj
      dsimp only; split_ifs with hj1 hj2 hj2
      · exact hm ⟨j₁.1, hj1⟩ ⟨j₂.1, hj2⟩ hj
      · exact COrientedPath.PathPos.le_endPos _
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · exact COrientedPath.PathPos.le_refl _
    · intro j
      dsimp only; split_ifs with hj
      · have hseg : inst.prefixSegs (i + 1) (by omega) j =
            inst.prefixSegs i (by omega) ⟨j.1, hj⟩ := by
          rw [inst.prefixSegs_apply, inst.prefixSegs_apply]
        rw [hseg]; exact hmem ⟨j.1, hj⟩
      · rw [COrientedPath.evalPos_endPos, hend']
        have hseg : inst.prefixSegs (i + 1) (by omega) j = inst.extSeg ⟨i + 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg]; exact hr_e
  · right
    have hsub : ({p₀} : Set Plane) ⊆
        inst.reachableSet i (by omega) (inst.minLinkDist i (by omega) + 1) (-c_a) := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact inst.lemma3_1_reachable_turn (by omega) (C.neg_mem c_a hca)
        (C.neg_ne_self_of_mem hca) hp₀
    exact psi_mono hsub (-c_a) c_j h2

/-! ### Master Lemma and Claim 3 (`main.tex:230-233`) -/

/-- **Master affine crossing lemma for Claim 3**:
if `det2 c_a c_j ≠ 0` and `x₁ < x₂ < x₃` along `e'` satisfy `e'.point x₂ ∈ ψ(a, c_a, c_j)` while
`e'.point x₁, e'.point x₃ ∉ ψ(a, c_a, c_j)`, then there exists `x* ∈ Set.Ioo x₁ x₃` such that
`e'.point x* ∈ PT(a, c_j)`. -/
public theorem claim3_master_internal_hit (e' : OrientedSegment C) {a : Set Plane}
    {c_a c_j : Plane} (hdet : det2 c_a c_j ≠ 0) {x₁ x₂ x₃ : ℝ}
    (hx12 : x₁ < x₂) (hx23 : x₂ < x₃)
    (hx1 : e'.point x₁ ∉ psi a c_a c_j) (hx3 : e'.point x₃ ∉ psi a c_a c_j)
    (hx2 : e'.point x₂ ∈ psi a c_a c_j) :
    ∃ x ∈ Set.Ioo x₁ x₃, e'.point x ∈ PT a c_j := by
  obtain ⟨q, hq, t₁, t₂, ht1, ht2, hpt2⟩ := mem_psi_iff.1 hx2
  let α (x : ℝ) := det2 (e'.point x - q) c_j / det2 c_a c_j
  let β (x : ℝ) := det2 c_a (e'.point x - q) / det2 c_a c_j
  have hcoord : ∀ x : ℝ, e'.point x = q + α x • c_a + β x • c_j := by
    intro x
    have hcr := cramer_plane hdet (e'.point x - q)
    calc e'.point x = q + (e'.point x - q) := by abel
      _ = q + (α x • c_a + β x • c_j) := by rw [hcr]
      _ = q + α x • c_a + β x • c_j := by abel
  have hmem_of_nn : ∀ x : ℝ, 0 ≤ α x → 0 ≤ β x → e'.point x ∈ psi a c_a c_j := fun x ha hb ↦
    mem_psi_iff.2 ⟨q, hq, α x, β x, ha, hb, hcoord x⟩
  have hα_aff : ∀ x y s : ℝ, α ((1 - s) * x + s * y) = (1 - s) * α x + s * α y := by
    intro x y s
    have hpt : e'.point ((1 - s) * x + s * y) - q =
        (1 - s) • (e'.point x - q) + s • (e'.point y - q) := by
      ext i; simp only [OrientedSegment.point_eq_add_smul, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply,
        smul_eq_mul]; ring
    dsimp only [α]
    rw [hpt, det2_add_left, det2_smul_left, det2_smul_left, add_div, mul_div_assoc, mul_div_assoc]
  have hβ_aff : ∀ x y s : ℝ, β ((1 - s) * x + s * y) = (1 - s) * β x + s * β y := by
    intro x y s
    have hpt : e'.point ((1 - s) * x + s * y) - q =
        (1 - s) • (e'.point x - q) + s • (e'.point y - q) := by
      ext i; simp only [OrientedSegment.point_eq_add_smul, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply,
        smul_eq_mul]; ring
    dsimp only [β]
    rw [hpt, det2_add_right, det2_smul_right, det2_smul_right, add_div, mul_div_assoc,
      mul_div_assoc]
  have hα2 : α x₂ = t₁ := by
    have hsub : e'.point x₂ - q = t₁ • c_a + t₂ • c_j := by rw [hpt2]; abel
    dsimp only [α]
    rw [hsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero,
      mul_div_cancel_right₀ _ hdet]
  have hβ2 : β x₂ = t₂ := by
    have hsub : e'.point x₂ - q = t₁ • c_a + t₂ • c_j := by rw [hpt2]; abel
    dsimp only [β]
    rw [hsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
      mul_div_cancel_right₀ _ hdet]
  have hnot1 : α x₁ < 0 ∨ β x₁ < 0 := by
    by_contra h; push Not at h; exact hx1 (hmem_of_nn x₁ h.1 h.2)
  have hnot3 : α x₃ < 0 ∨ β x₃ < 0 := by
    by_contra h; push Not at h; exact hx3 (hmem_of_nn x₃ h.1 h.2)
  have h13_pos : 0 < x₃ - x₁ := by linarith
  let lam := (x₂ - x₁) / (x₃ - x₁)
  have hlam0 : 0 < lam := div_pos (by linarith) h13_pos
  have hlam1 : 0 < 1 - lam := by
    dsimp only [lam]; rw [sub_pos, div_lt_one h13_pos]; linarith
  have hx2_eq : (1 - lam) * x₁ + lam * x₃ = x₂ := by
    dsimp only [lam]; field_simp [ne_of_gt h13_pos]; ring
  have hα_comb : (1 - lam) * α x₁ + lam * α x₃ = t₁ := by
    rw [← hα_aff x₁ x₃ lam, hx2_eq, hα2]
  have hβ_comb : (1 - lam) * β x₁ + lam * β x₃ = t₂ := by
    rw [← hβ_aff x₁ x₃ lam, hx2_eq, hβ2]
  rcases hnot1 with hα1 | hβ1
  · have hα3_nn : 0 ≤ α x₃ := by nlinarith
    have hβ3 : β x₃ < 0 := hnot3.resolve_left (not_lt.2 hα3_nn)
    have hβ1_nn : 0 ≤ β x₁ := by nlinarith
    have hdenom : 0 < α x₂ - α x₁ := by linarith
    let s := (-α x₁) / (α x₂ - α x₁)
    have hs0 : 0 < s := div_pos (by linarith) hdenom
    have hs1 : s ≤ 1 := (div_le_one hdenom).2 (by linarith)
    let xstar := (1 - s) * x₁ + s * x₂
    have hαstar : α xstar = 0 := by
      dsimp only [xstar]; rw [hα_aff x₁ x₂ s]; dsimp only [s]; field_simp [ne_of_gt hdenom]; ring
    have hβstar : 0 ≤ β xstar := by
      dsimp only [xstar]; rw [hβ_aff x₁ x₂ s]; nlinarith
    refine ⟨xstar, ⟨by dsimp only [xstar]; nlinarith, by dsimp only [xstar]; nlinarith⟩,
      mem_PT_iff.2 ⟨q, hq, β xstar, hβstar, ?_⟩⟩
    rw [hcoord xstar, hαstar, zero_smul, add_zero]
  · have hβ3_nn : 0 ≤ β x₃ := by nlinarith
    have hα3 : α x₃ < 0 := hnot3.resolve_right (not_lt.2 hβ3_nn)
    have hdenom : 0 < α x₂ - α x₃ := by linarith
    let s := α x₂ / (α x₂ - α x₃)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hdenom)
    have hs1 : s < 1 := (div_lt_one hdenom).2 (by linarith)
    let xstar := (1 - s) * x₂ + s * x₃
    have hαstar : α xstar = 0 := by
      dsimp only [xstar]; rw [hα_aff x₂ x₃ s]; dsimp only [s]; field_simp [ne_of_gt hdenom]; ring
    have hβstar : 0 ≤ β xstar := by
      dsimp only [xstar]; rw [hβ_aff x₂ x₃ s]; nlinarith
    refine ⟨xstar, ⟨by dsimp only [xstar]; nlinarith, by dsimp only [xstar]; nlinarith⟩,
      mem_PT_iff.2 ⟨q, hq, β xstar, hβstar, ?_⟩⟩
    rw [hcoord xstar, hαstar, zero_smul, add_zero]

/-- **Claim 3 (general subset & intermediate-merge form)**
(`main.tex:230-233`, ):
for disjoint segments `e, e'`, orientation `c_j ∈ C`, interval lists `B_list` (for `I^+(e_i, c_j)`),
`H_list` (for `I(e_i, -c_j)`), and ANY subset `A_list` of non-parallel `(c_a, a)` pairs such that
every `h ∈ H_list` and every `(_, a) ∈ A_list` is contained in some `b ∈ B_list` (Lemma 3.1),
the `IntervalList` covering
`((⋃ b ∈ B_list, PT(b, c_j)) ∪ (⋃ h ∈ H_list, ψ(h, -c_j, c_j)) ∪ (⋃ ca ∈ A_list, ψ)) ∩ e'`
has cardinality at most `max H_list.length B_list.length + 2`. -/
public theorem claim3_intervalList_bound {e e' : OrientedSegment C}
    (hdisj : Disjoint e.toSet e'.toSet) {c_j : Plane} (hcj : c_j ∈ C.dirs)
    (B_list H_list : List (SubInterval e.len))
    (A_list : List (Plane × SubInterval e.len))
    (hH_sub : ∀ h ∈ H_list, ∃ b ∈ B_list, h.toSet e ⊆ b.toSet e)
    (hA_ok : ∀ ca ∈ A_list, ca.1 ∈ C.dirs ∧ ca.1 ≠ c_j ∧ ca.1 ≠ -c_j ∧
      ∃ b ∈ B_list, ca.2.toSet e ⊆ b.toSet e)
    (il : IntervalList e'.len)
    (hil : il.unionSet e' =
      ((⋃ b ∈ B_list, PT (b.toSet e) c_j) ∪
       (⋃ h ∈ H_list, psi (h.toSet e) (-c_j) c_j) ∪
       (⋃ ca ∈ A_list, psi (ca.2.toSet e) ca.1 c_j)) ∩ e'.toSet) :
    il.card ≤ max H_list.length B_list.length + 2 := by
  have hpsi_opp : ∀ s : Set Plane, psi s (-c_j) c_j = PT s (-c_j) ∪ PT s c_j := by
    intro s; ext r; simp only [Set.mem_union, mem_psi_iff, mem_PT_iff]
    constructor
    · rintro ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩
      by_cases hle : t₁ ≤ t₂
      · exact Or.inr ⟨p, hp, t₂ - t₁, by linarith, by simp [smul_neg, sub_smul]; abel⟩
      · exact Or.inl ⟨p, hp, t₁ - t₂, by linarith, by simp [smul_neg, sub_smul]; abel⟩
    · rintro (⟨p, hp, t, ht, rfl⟩ | ⟨p, hp, t, ht, rfl⟩)
      · exact ⟨p, hp, t, 0, ht, le_rfl, by simp⟩
      · exact ⟨p, hp, 0, t, le_rfl, ht, by simp⟩
  by_cases hH_hit : ∃ h ∈ H_list, (PT (h.toSet e) (-c_j) ∩ e'.toSet).Nonempty
  · -- Subcase 1: `PT(h, -c_j) ∩ e' ≠ ∅` for some `h ∈ H_list`, so `PT(b, c_j) ∩ e' = ∅`
    -- (by Lemma 3.2).
    obtain ⟨h₀, _, hh₀_ne⟩ := hH_hit
    have hPT_empty : ∀ s ⊆ e.toSet, PT s c_j ∩ e'.toSet = ∅ := fun s hs ↦
      lemma3_2_pt_disjoint hdisj h₀.toSet_subset hs hh₀_ne
    have hleH : il.card ≤ H_list.length + 2 := by
      have hcard := il.card_le_of_internal_hits e' (H_list.map fun h ↦ PT (h.toSet e) (-c_j))
        (fun s hs ↦ by
          obtain ⟨h, _, rfl⟩ := List.mem_map.1 hs
          exact convex_PT (h.convex_toSet e) (-c_j))
        (fun s hs p ⟨hps, hpe'⟩ ↦ by
          obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hs
          rw [hil]
          refine ⟨Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨h, hh, ?_⟩)), hpe'⟩
          rw [hpsi_opp]; exact Or.inl hps)
        (fun x₁ x₂ x₃ hx1_0 hx12 hx23 hx3_L hx1 hx3 hx2 ↦ by
          have hx2' := hx2; rw [hil] at hx2'
          rcases hx2'.1 with (hB | hH) | hA
          · exfalso
            obtain ⟨b, _, hpb⟩ := Set.mem_iUnion₂.1 hB
            have hemp := hPT_empty (b.toSet e) (b.toSet_subset e)
            have : e'.point x₂ ∈ PT (b.toSet e) c_j ∩ e'.toSet := ⟨hpb, hx2'.2⟩
            rw [hemp] at this; exact this
          · obtain ⟨h, hh, hph⟩ := Set.mem_iUnion₂.1 hH
            rw [hpsi_opp] at hph
            rcases hph with hneg | hpos
            · exact ⟨PT (h.toSet e) (-c_j), List.mem_map.2 ⟨h, hh, rfl⟩, x₂, ⟨hx12, hx23⟩, hneg⟩
            · exfalso
              have hemp := hPT_empty (h.toSet e) (h.toSet_subset e)
              have : e'.point x₂ ∈ PT (h.toSet e) c_j ∩ e'.toSet := ⟨hpos, hx2'.2⟩
              rw [hemp] at this; exact this
          · exfalso
            obtain ⟨⟨c_a, a⟩, hca_mem, hpa⟩ := Set.mem_iUnion₂.1 hA
            obtain ⟨hca_dir, hne1, hne2, b, _, hab⟩ := hA_ok (c_a, a) hca_mem
            have hdet : det2 c_a c_j ≠ 0 := by
              intro h0
              rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c_a hca_dir) (C.unit_mem c_j hcj) h0
                with he | he
              · exact hne1 he.symm
              · exact hne2 (neg_eq_iff_eq_neg.1 he.symm)
            have hx1_not : e'.point x₁ ∉ psi (a.toSet e) c_a c_j := fun h ↦ by
              apply hx1; rw [hil]
              exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨(c_a, a), hca_mem, h⟩),
                (e'.mem_toSet_iff).2 ⟨x₁, ⟨hx1_0, by linarith⟩, rfl⟩⟩
            have hx3_not : e'.point x₃ ∉ psi (a.toSet e) c_a c_j := fun h ↦ by
              apply hx3; rw [hil]
              exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨(c_a, a), hca_mem, h⟩),
                (e'.mem_toSet_iff).2 ⟨x₃, ⟨by linarith, hx3_L⟩, rfl⟩⟩
            obtain ⟨xstar, ⟨hx1s, hxs3⟩, hpt⟩ :=
              claim3_master_internal_hit e' hdet hx12 hx23 hx1_not hx3_not hpa
            have hemp := hPT_empty (a.toSet e) (a.toSet_subset e)
            have : e'.point xstar ∈ PT (a.toSet e) c_j ∩ e'.toSet :=
              ⟨hpt, (e'.mem_toSet_iff).2 ⟨xstar, ⟨by linarith, by linarith⟩, rfl⟩⟩
            rw [hemp] at this; exact this)
      simpa only [List.length_map] using hcard
    exact le_trans hleH (Nat.add_le_add_right (le_max_left _ _) 2)
  · -- Subcase 2: `PT(h, -c_j) ∩ e' = ∅` for all `h ∈ H_list`, so every `ψ(h, -c_j, c_j) ∩ e'`
    -- is absorbed by `PT(b, c_j) ∩ e'`, and internal hits inject into `B_list`.
    push Not at hH_hit
    have hleB : il.card ≤ B_list.length + 2 := by
      have hcard := il.card_le_of_internal_hits e' (B_list.map fun b ↦ PT (b.toSet e) c_j)
        (fun s hs ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs
          exact convex_PT (b.convex_toSet e) c_j)
        (fun s hs p ⟨hps, hpe'⟩ ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
          rw [hil]
          exact ⟨Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨b, hb, hps⟩)), hpe'⟩)
        (fun x₁ x₂ x₃ hx1_0 hx12 hx23 hx3_L hx1 hx3 hx2 ↦ by
          have hx2' := hx2; rw [hil] at hx2'
          rcases hx2'.1 with (hB | hH) | hA
          · obtain ⟨b, hb, hpb⟩ := Set.mem_iUnion₂.1 hB
            exact ⟨PT (b.toSet e) c_j, List.mem_map.2 ⟨b, hb, rfl⟩, x₂, ⟨hx12, hx23⟩, hpb⟩
          · obtain ⟨h, hh, hph⟩ := Set.mem_iUnion₂.1 hH
            rw [hpsi_opp] at hph
            rcases hph with hneg | hpos
            · exfalso
              have hmem : e'.point x₂ ∈ PT (h.toSet e) (-c_j) ∩ e'.toSet := ⟨hneg, hx2'.2⟩
              rw [hH_hit h hh] at hmem; exact hmem
            · obtain ⟨b, hb, hhb⟩ := hH_sub h hh
              exact ⟨PT (b.toSet e) c_j, List.mem_map.2 ⟨b, hb, rfl⟩, x₂, ⟨hx12, hx23⟩,
                PT_mono hhb c_j hpos⟩
          · obtain ⟨⟨c_a, a⟩, hca_mem, hpa⟩ := Set.mem_iUnion₂.1 hA
            obtain ⟨hca_dir, hne1, hne2, b, hb, hab⟩ := hA_ok (c_a, a) hca_mem
            have hdet : det2 c_a c_j ≠ 0 := by
              intro h0
              rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c_a hca_dir) (C.unit_mem c_j hcj) h0
                with he | he
              · exact hne1 he.symm
              · exact hne2 (neg_eq_iff_eq_neg.1 he.symm)
            have hx1_not : e'.point x₁ ∉ psi (a.toSet e) c_a c_j := fun h ↦ by
              apply hx1; rw [hil]
              exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨(c_a, a), hca_mem, h⟩),
                (e'.mem_toSet_iff).2 ⟨x₁, ⟨hx1_0, by linarith⟩, rfl⟩⟩
            have hx3_not : e'.point x₃ ∉ psi (a.toSet e) c_a c_j := fun h ↦ by
              apply hx3; rw [hil]
              exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨(c_a, a), hca_mem, h⟩),
                (e'.mem_toSet_iff).2 ⟨x₃, ⟨by linarith, hx3_L⟩, rfl⟩⟩
            obtain ⟨xstar, hxoo, hpt⟩ :=
              claim3_master_internal_hit e' hdet hx12 hx23 hx1_not hx3_not hpa
            exact ⟨PT (b.toSet e) c_j, List.mem_map.2 ⟨b, hb, rfl⟩, xstar, hxoo,
              PT_mono hab c_j hpt⟩)
      simpa only [List.length_map] using hcard
    exact le_trans hleB (Nat.add_le_add_right (le_max_right _ _) 2)

/-! ### Master Convexity Lemma and Claim 4 (`main.tex:541-544`) -/

/-- **Master convexity lemma for Claim 4**:
if `c_j ∈ {c_{a-1}, c_a, c_{a+1}}`, `det2 c_b c_j ≠ 0`, and `b ⊆ Δ_a`, then the complement
`(Δ_a ∪ ψ(b, c_b, c_j))ᶜ` is convex in `Plane`. -/
public theorem convex_compl_delta_union_psi {a₀ b : Set Plane} {c_a c_b c_j : Plane}
    (hca : c_a ∈ C.dirs) (hadj : c_j = C.cwPrev c_a ∨ c_j = c_a ∨ c_j = C.cwNext c_a)
    (hdet : det2 c_b c_j ≠ 0) (hb : b ⊆ deltaRegion C a₀ c_a) :
    Convex ℝ (deltaRegion C a₀ c_a ∪ psi b c_b c_j)ᶜ := by
  intro p hp q hq α β hα hβ hsum hr
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hp hq
  have hr_not_del : α • p + β • q ∉ deltaRegion C a₀ c_a :=
    convex_compl_deltaRegion hca hp.1 hq.1 hα hβ hsum
  rcases hr with hr_del | hr_psi
  · exact hr_not_del hr_del
  · obtain ⟨q₀, hq₀b, t₁, t₂, ht1, ht2, hreq⟩ := mem_psi_iff.1 hr_psi
    have hq₀_del : q₀ ∈ deltaRegion C a₀ c_a := hb hq₀b
    have ht1_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht1 with rfl | hpos
      · exfalso
        rw [zero_smul, add_zero] at hreq
        rw [hreq] at hr_not_del
        exact hr_not_del (deltaRegion_add_ray_subset hca hadj hq₀_del ht2)
      · exact hpos
    let up := det2 (p - q₀) c_j / det2 c_b c_j
    let vp := det2 c_b (p - q₀) / det2 c_b c_j
    let uq := det2 (q - q₀) c_j / det2 c_b c_j
    let vq := det2 c_b (q - q₀) / det2 c_b c_j
    have hp_eq : p = q₀ + up • c_b + vp • c_j := by
      have hcr := cramer_plane hdet (p - q₀)
      calc p = q₀ + (p - q₀) := by abel
        _ = q₀ + (up • c_b + vp • c_j) := by rw [hcr]
        _ = q₀ + up • c_b + vp • c_j := by abel
    have hq_eq : q = q₀ + uq • c_b + vq • c_j := by
      have hcr := cramer_plane hdet (q - q₀)
      calc q = q₀ + (q - q₀) := by abel
        _ = q₀ + (uq • c_b + vq • c_j) := by rw [hcr]
        _ = q₀ + uq • c_b + vq • c_j := by abel
    have hr_sub : α • p + β • q - q₀ = α • (p - q₀) + β • (q - q₀) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination q₀.ofLp i * hsum
    have hu_comb : α * up + β * uq = t₁ := by
      have h1 : det2 (α • p + β • q - q₀) c_j = t₁ * det2 c_b c_j := by
        rw [hreq]; have : q₀ + t₁ • c_b + t₂ • c_j - q₀ = t₁ • c_b + t₂ • c_j := by abel
        rw [this, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
      dsimp only [up, uq]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← det2_smul_left, ← det2_smul_left,
        ← det2_add_left, ← hr_sub, h1, mul_div_cancel_right₀ _ hdet]
    have hv_comb : α * vp + β * vq = t₂ := by
      have h1 : det2 c_b (α • p + β • q - q₀) = t₂ * det2 c_b c_j := by
        rw [hreq]; have : q₀ + t₁ • c_b + t₂ • c_j - q₀ = t₁ • c_b + t₂ • c_j := by abel
        rw [this, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
      dsimp only [vp, vq]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← det2_smul_right, ← det2_smul_right,
        ← det2_add_right, ← hr_sub, h1, mul_div_cancel_right₀ _ hdet]
    have hnot_p : up < 0 ∨ vp < 0 := by
      by_contra h; push Not at h
      exact hp.2 (mem_psi_iff.2 ⟨q₀, hq₀b, up, vp, h.1, h.2, hp_eq⟩)
    have hnot_q : uq < 0 ∨ vq < 0 := by
      by_contra h; push Not at h
      exact hq.2 (mem_psi_iff.2 ⟨q₀, hq₀b, uq, vq, h.1, h.2, hq_eq⟩)
    have hex_w : ∃ (w : Plane) (uw vw : ℝ), w ∉ deltaRegion C a₀ c_a ∧
        w = q₀ + uw • c_b + vw • c_j ∧ uw < 0 ∧ 0 ≤ vw := by
      rcases hnot_p with hup | hvp
      · have huq_nn : 0 ≤ uq := by nlinarith
        have hvq : vq < 0 := hnot_q.resolve_left (not_lt.2 huq_nn)
        have hvp_nn : 0 ≤ vp := by
          by_contra hlt; push Not at hlt
          rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith
        exact ⟨p, up, vp, hp.1, hp_eq, hup, hvp_nn⟩
      · have hvq_nn : 0 ≤ vq := by
          by_contra hlt; push Not at hlt
          rcases eq_or_lt_of_le hα with rfl | hα_pos <;> nlinarith
        have huq : uq < 0 := hnot_q.resolve_right (not_lt.2 hvq_nn)
        exact ⟨q, uq, vq, hq.1, hq_eq, huq, hvq_nn⟩
    obtain ⟨w, uw, vw, hw_not_del, hw_eq, huw, hvw⟩ := hex_w
    have ⟨hinvL, hinvR⟩ := C.det2_delta_invariance hca hadj
    obtain ⟨x₀, hx₀, hL | hR⟩ := (deltaRegion_eq_union_halfPlanes hca).1 hq₀_del
    · have hrL : 0 < det2 (C.cwNext (-c_a)) (α • p + β • q - x₀) := by
        by_contra hle; push Not at hle
        exact hr_not_del ((deltaRegion_eq_union_halfPlanes hca).2 ⟨x₀, hx₀, Or.inl hle⟩)
      have hsub_r : α • p + β • q - x₀ = (q₀ - x₀) + t₁ • c_b + t₂ • c_j := by rw [hreq]; abel
      rw [hsub_r, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right] at hrL
      have hcb_pos : 0 < det2 (C.cwNext (-c_a)) c_b := by nlinarith
      have hsub_w : w - x₀ = (q₀ - x₀) + uw • c_b + vw • c_j := by rw [hw_eq]; abel
      have hwL : det2 (C.cwNext (-c_a)) (w - x₀) ≤ 0 := by
        rw [hsub_w, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right]
        nlinarith
      exact hw_not_del ((deltaRegion_eq_union_halfPlanes hca).2 ⟨x₀, hx₀, Or.inl hwL⟩)
    · have hrR : det2 (C.cwPrev (-c_a)) (α • p + β • q - x₀) < 0 := by
        by_contra hge; push Not at hge
        exact hr_not_del ((deltaRegion_eq_union_halfPlanes hca).2 ⟨x₀, hx₀, Or.inr hge⟩)
      have hsub_r : α • p + β • q - x₀ = (q₀ - x₀) + t₁ • c_b + t₂ • c_j := by rw [hreq]; abel
      rw [hsub_r, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right] at hrR
      have hcb_neg : det2 (C.cwPrev (-c_a)) c_b < 0 := by nlinarith
      have hsub_w : w - x₀ = (q₀ - x₀) + uw • c_b + vw • c_j := by rw [hw_eq]; abel
      have hwR : 0 ≤ det2 (C.cwPrev (-c_a)) (w - x₀) := by
        rw [hsub_w, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right]
        nlinarith
      exact hw_not_del ((deltaRegion_eq_union_halfPlanes hca).2 ⟨x₀, hx₀, Or.inr hwR⟩)

/-- Whenever `e` is not parallel to `c_a` (`e.dir ≠ c_a` and `e.dir ≠ -c_a`) and `a₀ ⊆ e.toSet`
is nonempty, the entire segment `e.toSet` is contained in `Δ_{a₀}`. -/
public theorem seg_subset_deltaRegion_of_not_parallel {e : OrientedSegment C} {a₀ : Set Plane}
    (ha₀_ne : a₀.Nonempty) (ha₀_sub : a₀ ⊆ e.toSet) {c_a : Plane} (hca : c_a ∈ C.dirs)
    (hne1 : e.dir ≠ c_a) (hne2 : e.dir ≠ -c_a) :
    e.toSet ⊆ deltaRegion C a₀ c_a := by
  obtain ⟨p₀, hp₀⟩ := ha₀_ne
  obtain ⟨t₀, _, rfl⟩ := (e.mem_toSet_iff).1 (ha₀_sub hp₀)
  intro q hq
  obtain ⟨t, _, rfl⟩ := (e.mem_toSet_iff).1 hq
  rw [deltaRegion_eq_union_halfPlanes hca]
  refine ⟨e.point t₀, hp₀, ?_⟩
  have hsub : e.point t - e.point t₀ = (t - t₀) • e.dir := by
    simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
  have hdet_ne : det2 c_a e.dir ≠ 0 := by
    intro h0
    rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c_a hca) (C.unit_mem e.dir e.dir_mem) h0
      with he | he
    · exact hne1 he
    · exact hne2 he
  by_cases hle : t₀ ≤ t
  · rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · right
      rw [hsub, det2_smul_right]
      exact mul_nonneg (by linarith) (C.det2_cwPrev_neg_ge_zero hca e.dir_mem (Or.inl hlt))
    · left
      rw [hsub, det2_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (C.det2_cwNext_neg_le_zero hca e.dir_mem (Or.inl hgt))
  · have hsub' : e.point t - e.point t₀ = (t₀ - t) • (-e.dir) := by
      simp only [OrientedSegment.point_eq_add_smul, smul_neg, sub_smul]; abel
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · left
      rw [hsub', det2_smul_right]
      have hpos : 0 < det2 c_a (-e.dir) := by rw [det2_neg_right]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (C.det2_cwNext_neg_le_zero hca (C.neg_mem e.dir e.dir_mem) (Or.inl hpos))
    · right
      rw [hsub', det2_smul_right]
      have hneg : det2 c_a (-e.dir) < 0 := by rw [det2_neg_right]; linarith
      exact mul_nonneg (by linarith)
        (C.det2_cwPrev_neg_ge_zero hca (C.neg_mem e.dir e.dir_mem) (Or.inl hneg))

/-- If `e_i` is parallel to `c_a` (`c_a = ±e_i.dir`) and some point on `e_i` is reachable in the
minimum link count `l(e_i)` ending in `c_a`, then EVERY point on `e_i` is reachable in `l(e_i)`
links ending in `c_a` (since `e_{i-1} ∩ e_i = ∅` forces the last link to enter `e_i` from strictly
outside `e_i`). -/
public theorem ProblemInstance.reachableSet_minLinkDist_eq_full_of_parallel {n : ℕ}
    (inst : ProblemInstance C n) (hne_st : n = 0 → inst.s ≠ inst.t)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) {c_a : Plane}
    (hpar : c_a = (inst.extSeg ⟨i, by omega⟩).dir ∨ c_a = -(inst.extSeg ⟨i, by omega⟩).dir)
    (hne : (inst.reachableSet i hi2 (inst.minLinkDist i hi2) c_a).Nonempty) :
    inst.reachableSet i hi2 (inst.minLinkDist i hi2) c_a = (inst.extSeg ⟨i, by omega⟩).toSet := by
  set ei := inst.extSeg ⟨i, by omega⟩
  apply Set.Subset.antisymm (fun p hp ↦ ((inst.mem_reachableSet_iff _ _ _ _ _).1 hp).1)
  obtain ⟨p₀, hp₀_mem⟩ := hne
  obtain ⟨hp₀_e, hreach₀⟩ := (inst.mem_reachableSet_iff _ _ _ _ _).1 hp₀_mem
  obtain ⟨π, hstart, hend, hlen, hvis, hne_π, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hreach₀
  have hpi_len : π.links.length = inst.minLinkDist i hi2 := hlen
  obtain ⟨u₀, ⟨hu0_lo, hu0_hi⟩, hp0_eq⟩ := (ei.mem_toSet_iff).1 hp₀_e
  obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
  have hlen_pos : 0 < π.links.length := List.length_pos_of_ne_nil hne_π
  let k := π.links.length - 1
  have hk_lt : k < π.links.length := by omega
  let lastL := π.links[k]'hk_lt
  have hlast_dir : lastL.dir = c_a := by
    rw [COrientedPath.lastDir_eq_getLast, List.getLast_eq_getElem] at hlast
    exact hlast
  let v_start := π.vertex k
  have hp0_v : p₀ = v_start + lastL.len • c_a := by
    have hsplit : π.links = π.links.take k ++ [lastL] := by
      have h1 := List.dropLast_append_getLast hne_π
      have h2 : π.links.dropLast = π.links.take k := List.dropLast_eq_take
      have h3 : π.links.getLast hne_π = lastL := List.getLast_eq_getElem hne_π
      rw [h2, h3] at h1; exact h1.symm
    rw [← hend, COrientedPath.endpoint_eq_add_displacement]
    conv_lhs => rw [hsplit]
    rw [COrientedPath.linksDisplacement_append, COrientedPath.linksDisplacement_cons,
      COrientedPath.linksDisplacement_nil, add_zero, ← add_assoc,
      ← COrientedPath.vertex_eq_add_take, hlast_dir]
  have hdisj_prev : Disjoint (inst.extSeg ⟨i - 1, by omega⟩).toSet ei.toSet := by
    have h := inst.consecutive_disjoint hne_st (i - 1) (by omega)
    have h1 : (⟨i - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨i, by omega⟩ := by ext; dsimp; omega
    rwa [h1] at h
  -- Prove `v_start ∉ ei.toSet` using minimality of `l(e_i)` and `e_{i-1} ∩ e_i = ∅`.
  have hv_not_ei : v_start ∉ ei.toSet := by
    intro hv_in
    by_cases hk0 : k = 0
    · have hv_s : v_start = inst.s := by
        dsimp only [v_start]; rw [hk0, COrientedPath.vertex_eq_add_take, List.take_zero,
          COrientedPath.linksDisplacement_nil, add_zero, hstart]
      rw [hv_s] at hv_in
      by_cases hi1_eq : i = 1
      · have hs0 : inst.s ∈ (inst.extSeg ⟨0, by omega⟩).toSet := by
          rw [inst.extSeg_zero_toSet]; exact Set.mem_singleton _
        have hdisj0 := inst.consecutive_disjoint hne_st 0 (Nat.zero_le n)
        have h1eq : inst.extSeg ⟨0 + 1, by omega⟩ = ei :=
          congrArg inst.extSeg (Fin.ext (by dsimp; exact hi1_eq.symm))
        rw [h1eq] at hdisj0
        exact Set.disjoint_left.1 hdisj0 hs0 hv_in
      · have hpos_prev := hmem ⟨i - 2, by omega⟩
        have hseg_prev : inst.prefixSegs i hi2 ⟨i - 2, by omega⟩ =
            inst.extSeg ⟨i - 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg_prev] at hpos_prev
        have hpi_len1 : π.links.length = 1 := by omega
        have hidx0 : (pos ⟨i - 2, by omega⟩).idx = 0 := by
          rcases (pos ⟨i - 2, by omega⟩).idx_bound with h | ⟨_, h⟩
          · change (pos ⟨i - 2, by omega⟩).idx < π.links.length at h; omega
          · exact h
        have hidx0_lt : (pos ⟨i - 2, by omega⟩).idx < π.links.length := by omega
        have hq_ev : π.evalPos (pos ⟨i - 2, by omega⟩) =
            v_start + (pos ⟨i - 2, by omega⟩).param • c_a := by
          rw [COrientedPath.evalPos_of_lt _ hidx0_lt]
          have hget : (π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx0_lt).dir = c_a := by
            have : π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx0_lt = lastL := by congr 1; omega
            rw [this, hlast_dir]
          rw [hget, hidx0, ← hk0]
        have hq_in_ei : π.evalPos (pos ⟨i - 2, by omega⟩) ∈ ei.toSet := by
          rw [hq_ev]
          have hp_le := (pos ⟨i - 2, by omega⟩).param_le hidx0_lt
          have hll_eq : (π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx0_lt).len = lastL.len := by
            congr 2; omega
          rw [hll_eq] at hp_le
          by_cases hll0 : lastL.len = 0
          · have hp0 : (pos ⟨i - 2, by omega⟩).param = 0 := by
              linarith [(pos ⟨i - 2, by omega⟩).param_nonneg]
            rw [hp0, zero_smul, add_zero, hv_s]; exact hv_in
          · have hll_pos : 0 < lastL.len := lt_of_le_of_ne lastL.len_nonneg (Ne.symm hll0)
            let s := (pos ⟨i - 2, by omega⟩).param / lastL.len
            have hs0 : 0 ≤ s := div_nonneg (pos ⟨i - 2, by omega⟩).param_nonneg (le_of_lt hll_pos)
            have hs1 : s ≤ 1 := (div_le_one hll_pos).2 hp_le
            have hconv : v_start + (pos ⟨i - 2, by omega⟩).param • c_a =
                (1 - s) • v_start + s • p₀ := by
              rw [hp0_v]; ext j
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
              field_simp [ne_of_gt hll_pos]; ring
            rw [hconv]
            exact ei.convex_toSet (by rwa [hv_s]) hp₀_e (by linarith) hs0 (by ring)
        exact Set.disjoint_left.1 hdisj_prev hpos_prev hq_in_ei
    · -- `k ≥ 1`: check whether `e_1, ..., e_{i-1}` are all visited before `v_start`.
      have hk_pos : 1 ≤ k := by omega
      let prevEnd : COrientedPath.PathPos π :=
        { idx := k - 1, param := (π.links[k - 1]'(by omega)).len,
          idx_bound := Or.inl (by change k - 1 < π.links.length; omega),
          param_nonneg := (π.links[k - 1]'(by omega)).len_nonneg,
          param_le := fun _ ↦ le_rfl,
          param_zero_of_empty := fun h0 ↦ by change π.links.length = 0 at h0; omega }
      have hprev_lt : prevEnd.idx < π.links.length := by dsimp only [prevEnd]; omega
      have hprevEnd_ev : π.evalPos prevEnd = v_start := by
        dsimp only [v_start]
        rw [COrientedPath.evalPos_of_lt prevEnd hprev_lt, COrientedPath.vertex_eq_add_take,
          COrientedPath.vertex_eq_add_take]
        have htake : π.links.take k = π.links.take (k - 1) ++ [π.links[k - 1]'(by omega)] := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, List.take_add_one, List.getElem?_eq_getElem (by omega),
            Option.toList_some]
        rw [htake, COrientedPath.linksDisplacement_append, COrientedPath.linksDisplacement_cons,
          COrientedPath.linksDisplacement_nil, add_zero, add_assoc]
      by_cases hall : ∀ j : Fin (i - 1), COrientedPath.PathPos.le (pos ⟨j.1, by omega⟩) prevEnd
      · -- Then `π.takePos prevEnd` visits `e_1, ..., e_i` in `k < l(e_i)` links — contradiction!
        let π' := π.takePos prevEnd
        have hlen' : π'.length = k := by
          rw [π.takePos_length_of_lt prevEnd hprev_lt]; dsimp only [prevEnd]; omega
        have hend' : π'.endpoint = v_start := (π.takePos_endpoint prevEnd).trans hprevEnd_ev
        have hlift : ∀ j : Fin (i - 1), ∃ q : COrientedPath.PathPos π',
            q.idx = (pos ⟨j.1, by omega⟩).idx ∧ q.param = (pos ⟨j.1, by omega⟩).param ∧
            π'.evalPos q = π.evalPos (pos ⟨j.1, by omega⟩) := fun j ↦
          π.exists_liftPos_takePos prevEnd (pos ⟨j.1, by omega⟩) (hall j)
        choose ql hqi hqp hqe using hlift
        have hvis' : π'.VisitsInOrder (inst.prefixSegs i hi2) := by
          rw [COrientedPath.visitsInOrder_iff]
          refine ⟨fun j ↦ if hj : j.1 < i - 1 then ql ⟨j.1, hj⟩ else π'.endPos, ?_, ?_⟩
          · intro j₁ j₂ hj
            dsimp only; split_ifs with h1 h2 h2
            · have := (COrientedPath.PathPos.le_iff _ _).1
                (hm ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ hj)
              rw [COrientedPath.PathPos.le_iff, hqi, hqi, hqp, hqp]; exact this
            · exact COrientedPath.PathPos.le_endPos _
            · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
            · exact COrientedPath.PathPos.le_refl _
          · intro j
            dsimp only; split_ifs with hj
            · rw [hqe ⟨j.1, hj⟩]; exact hmem ⟨j.1, by omega⟩
            · rw [COrientedPath.evalPos_endPos, hend']
              have hseg : inst.prefixSegs i hi2 j = ei := by
                rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
              rw [hseg]; exact hv_in
        have hle := inst.minLinkDist_le_of_path hi2 π'
          ((π.takePos_start prevEnd).trans hstart) (hend'.symm ▸ hv_in) hvis'
        omega
      · -- Otherwise `pos (i - 2)` lies on link `k`, so its point lies in `[v_start, p₀] ⊆ ei`,
        -- contradicting `e_{i-1} ∩ e_i = ∅`!
        push Not at hall
        obtain ⟨j, hj_not⟩ := hall
        have hi2_ge : 2 ≤ i := by have := j.2; omega
        have hj_le_last : COrientedPath.PathPos.le (pos ⟨j.1, by omega⟩)
            (pos ⟨i - 2, by omega⟩) := hm ⟨j.1, by omega⟩ ⟨i - 2, by omega⟩
          (Fin.mk_le_mk.2 (by omega))
        have hprev_gt : ¬ COrientedPath.PathPos.le (pos ⟨i - 2, by omega⟩) prevEnd :=
          fun h ↦ hj_not (COrientedPath.PathPos.le_trans hj_le_last h)
        have hidx_k : (pos ⟨i - 2, by omega⟩).idx = k := by
          have hlt := (pos ⟨i - 2, by omega⟩).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by
            change π.links.length = 0 at h0; omega)
          change (pos ⟨i - 2, by omega⟩).idx < π.links.length at hlt
          by_contra hne_k
          have hle_k1 : (pos ⟨i - 2, by omega⟩).idx ≤ k - 1 := by omega
          apply hprev_gt
          rw [COrientedPath.PathPos.le_iff]
          rcases eq_or_lt_of_le hle_k1 with heq | hlt'
          · right; refine ⟨heq, ?_⟩
            have hple := (pos ⟨i - 2, by omega⟩).param_le hlt
            have : π.links[(pos ⟨i - 2, by omega⟩).idx]'hlt = π.links[k - 1]'(by omega) := by
              congr 1
            rwa [this] at hple
          · left; exact hlt'
        have hpos_prev := hmem ⟨i - 2, by omega⟩
        have hseg_prev : inst.prefixSegs i hi2 ⟨i - 2, by omega⟩ =
            inst.extSeg ⟨i - 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg_prev] at hpos_prev
        have hidx_k_lt : (pos ⟨i - 2, by omega⟩).idx < π.links.length := by omega
        have hq_ev : π.evalPos (pos ⟨i - 2, by omega⟩) =
            v_start + (pos ⟨i - 2, by omega⟩).param • c_a := by
          rw [COrientedPath.evalPos_of_lt _ hidx_k_lt]
          have hget2 : (π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx_k_lt).dir = c_a := by
            have : π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx_k_lt = lastL := by congr 1
            rw [this, hlast_dir]
          rw [hget2, hidx_k]
        have hp_le : (pos ⟨i - 2, by omega⟩).param ≤ lastL.len := by
          have := (pos ⟨i - 2, by omega⟩).param_le hidx_k_lt
          have hget : π.links[(pos ⟨i - 2, by omega⟩).idx]'hidx_k_lt = lastL := by congr 1
          rwa [hget] at this
        have hq_in_ei : π.evalPos (pos ⟨i - 2, by omega⟩) ∈ ei.toSet := by
          rw [hq_ev]
          by_cases hll0 : lastL.len = 0
          · have hp0 : (pos ⟨i - 2, by omega⟩).param = 0 := by
              linarith [(pos ⟨i - 2, by omega⟩).param_nonneg]
            rw [hp0, zero_smul, add_zero]; exact hv_in
          · have hll_pos : 0 < lastL.len := lt_of_le_of_ne lastL.len_nonneg (Ne.symm hll0)
            let s := (pos ⟨i - 2, by omega⟩).param / lastL.len
            have hs0 : 0 ≤ s := div_nonneg (pos ⟨i - 2, by omega⟩).param_nonneg (le_of_lt hll_pos)
            have hs1 : s ≤ 1 := (div_le_one hll_pos).2 hp_le
            have hconv : v_start + (pos ⟨i - 2, by omega⟩).param • c_a =
                (1 - s) • v_start + s • p₀ := by
              rw [hp0_v]; ext m
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
              field_simp [ne_of_gt hll_pos]; ring
            rw [hconv]
            exact ei.convex_toSet hv_in hp₀_e (by linarith) hs0 (by ring)
        exact Set.disjoint_left.1 hdisj_prev hpos_prev hq_in_ei
  -- Since `v_start ∉ ei.toSet`, `p₀ = v_start + lastL.len • c_a ∈ ei.toSet`, and `c_a = ±ei.dir`,
  -- every point `q = ei.point u ∈ ei.toSet` lies further along `Ray(v_start, c_a)` than `v_start`
  -- AND further than any visit point on `e_{i-1}` along the last link!
  intro q hq_ei
  obtain ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩ := (ei.mem_toSet_iff).1 hq_ei
  rw [inst.mem_reachableSet_iff]
  refine ⟨(ei.mem_toSet_iff).2 ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩, ?_⟩
  -- Compute the positive new length `t_new` along `c_a` from `v_start` to `ei.point u`.
  have hnew : ∃ t_new : ℝ, 0 ≤ t_new ∧ ei.point u = v_start + t_new • c_a ∧
      ∀ j : Fin (i - 1), (pos ⟨j.1, by omega⟩).idx = k →
        (pos ⟨j.1, by omega⟩).param ≤ t_new := by
    rcases hpar with hca_pos | hca_neg
    · have hv_eq : v_start = ei.point (u₀ - lastL.len) := by
        have : v_start = p₀ - lastL.len • c_a := by rw [hp0_v]; abel
        rw [this, hp0_eq, hca_pos]
        simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
      have hv_lt0 : u₀ - lastL.len < 0 := by
        by_contra hge; push Not at hge
        exact hv_not_ei ((ei.mem_toSet_iff).2
          ⟨u₀ - lastL.len, ⟨hge, by linarith [lastL.len_nonneg]⟩, hv_eq⟩)
      refine ⟨u - (u₀ - lastL.len), by linarith, ?_, fun j hj_k ↦ ?_⟩
      · rw [hv_eq, hca_pos]; simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
      · have hi2_ge : 2 ≤ i := by have := j.2; omega
        have hj_le := hm ⟨j.1, by omega⟩ ⟨i - 2, by omega⟩ (Fin.mk_le_mk.2 (by omega))
        have hprev_k : (pos ⟨i - 2, by omega⟩).idx = k := by
          have h1 := (COrientedPath.PathPos.le_iff _ _).1 hj_le
          have h2 := (pos ⟨i - 2, by omega⟩).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by
            change π.links.length = 0 at h0; omega)
          change (pos ⟨i - 2, by omega⟩).idx < π.links.length at h2
          rcases h1 with hlt | ⟨heq, _⟩ <;> omega
        have hprev_ge : (pos ⟨j.1, by omega⟩).param ≤ (pos ⟨i - 2, by omega⟩).param := by
          rcases (COrientedPath.PathPos.le_iff _ _).1 hj_le with hlt | ⟨_, hle⟩
          · omega
          · exact hle
        have hpos_prev := hmem ⟨i - 2, by omega⟩
        have hseg_prev : inst.prefixSegs i hi2 ⟨i - 2, by omega⟩ =
            inst.extSeg ⟨i - 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg_prev] at hpos_prev
        have hprev_lt : (pos ⟨i - 2, by omega⟩).idx < π.links.length := by omega
        have hq_ev : π.evalPos (pos ⟨i - 2, by omega⟩) =
            ei.point (u₀ - lastL.len + (pos ⟨i - 2, by omega⟩).param) := by
          rw [COrientedPath.evalPos_of_lt _ hprev_lt]
          have hget : (π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt).dir = ei.dir := by
            have : π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt = lastL := by congr 1
            rw [this, hlast_dir, hca_pos]
          rw [hget, hprev_k]
          change v_start + (pos ⟨i - 2, by omega⟩).param • ei.dir = _
          rw [hv_eq]; simp only [OrientedSegment.point_eq_add_smul, add_smul, sub_smul]; abel
        have hple : (pos ⟨i - 2, by omega⟩).param ≤ lastL.len := by
          have := (pos ⟨i - 2, by omega⟩).param_le hprev_lt
          have hget : π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt = lastL := by congr 1
          rwa [hget] at this
        have hprev_lt0 : u₀ - lastL.len + (pos ⟨i - 2, by omega⟩).param < 0 := by
          by_contra hge; push Not at hge
          have hin : π.evalPos (pos ⟨i - 2, by omega⟩) ∈ ei.toSet :=
            (ei.mem_toSet_iff).2 ⟨_, ⟨hge, by linarith⟩, hq_ev⟩
          exact Set.disjoint_left.1 hdisj_prev hpos_prev hin
        linarith
    · have hv_eq : v_start = ei.point (u₀ + lastL.len) := by
        have : v_start = p₀ - lastL.len • c_a := by rw [hp0_v]; abel
        rw [this, hp0_eq, hca_neg]
        simp only [OrientedSegment.point_eq_add_smul, smul_neg, add_smul]; abel
      have hv_gtL : ei.len < u₀ + lastL.len := by
        by_contra hle; push Not at hle
        exact hv_not_ei ((ei.mem_toSet_iff).2
          ⟨u₀ + lastL.len, ⟨by linarith [lastL.len_nonneg], hle⟩, hv_eq⟩)
      refine ⟨u₀ + lastL.len - u, by linarith, ?_, fun j hj_k ↦ ?_⟩
      · rw [hv_eq, hca_neg]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, sub_smul,
        add_smul]; abel
      · have hi2_ge : 2 ≤ i := by have := j.2; omega
        have hj_le := hm ⟨j.1, by omega⟩ ⟨i - 2, by omega⟩ (Fin.mk_le_mk.2 (by omega))
        have hprev_k : (pos ⟨i - 2, by omega⟩).idx = k := by
          have h1 := (COrientedPath.PathPos.le_iff _ _).1 hj_le
          have h2 := (pos ⟨i - 2, by omega⟩).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by
            change π.links.length = 0 at h0; omega)
          change (pos ⟨i - 2, by omega⟩).idx < π.links.length at h2
          rcases h1 with hlt | ⟨heq, _⟩ <;> omega
        have hprev_ge : (pos ⟨j.1, by omega⟩).param ≤ (pos ⟨i - 2, by omega⟩).param := by
          rcases (COrientedPath.PathPos.le_iff _ _).1 hj_le with hlt | ⟨_, hle⟩
          · omega
          · exact hle
        have hpos_prev := hmem ⟨i - 2, by omega⟩
        have hseg_prev : inst.prefixSegs i hi2 ⟨i - 2, by omega⟩ =
            inst.extSeg ⟨i - 1, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg_prev] at hpos_prev
        have hprev_lt : (pos ⟨i - 2, by omega⟩).idx < π.links.length := by omega
        have hq_ev : π.evalPos (pos ⟨i - 2, by omega⟩) =
            ei.point (u₀ + lastL.len - (pos ⟨i - 2, by omega⟩).param) := by
          rw [COrientedPath.evalPos_of_lt _ hprev_lt]
          have hget : (π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt).dir = -ei.dir := by
            have : π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt = lastL := by congr 1
            rw [this, hlast_dir, hca_neg]
          rw [hget, hprev_k]
          change v_start + (pos ⟨i - 2, by omega⟩).param • (-ei.dir) = _
          rw [hv_eq]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, add_smul,
            sub_smul]; abel
        have hple : (pos ⟨i - 2, by omega⟩).param ≤ lastL.len := by
          have := (pos ⟨i - 2, by omega⟩).param_le hprev_lt
          have hget : π.links[(pos ⟨i - 2, by omega⟩).idx]'hprev_lt = lastL := by congr 1
          rwa [hget] at this
        have hprev_gtL : ei.len < u₀ + lastL.len - (pos ⟨i - 2, by omega⟩).param := by
          by_contra hle; push Not at hle
          have hin : π.evalPos (pos ⟨i - 2, by omega⟩) ∈ ei.toSet :=
            (ei.mem_toSet_iff).2 ⟨_, ⟨by linarith, hle⟩, hq_ev⟩
          exact Set.disjoint_left.1 hdisj_prev hpos_prev hin
        linarith
  obtain ⟨t_new, ht_new, hq_v, ht_ge_prev⟩ := hnew
  -- Construct `π_new` by replacing the last link's length with `t_new`.
  let newLast : Link C := ⟨c_a, t_new, hlast_dir ▸ lastL.dir_mem, ht_new⟩
  let newLinks : List (Link C) := π.links.take k ++ [newLast]
  have hlen_take : (π.links.take k).length = k := List.length_take_of_le (by omega)
  have hlen_new : newLinks.length = π.links.length := by
    simp only [newLinks, List.length_append, hlen_take, List.length_singleton]; omega
  let π_new : COrientedPath C := {
    start := π.start
    links := newLinks
    adj_ne := by
      intro m hm
      rw [hlen_new] at hm
      have h1 : newLinks[m]'(by rw [hlen_new]; omega) = π.links[m]'(by omega) := by
        simp only [newLinks]
        rw [List.getElem_append_left (by rw [hlen_take]; omega), List.getElem_take]
      rw [h1]
      by_cases hm1 : m + 1 < k
      · have h2 : newLinks[m + 1]'(by rw [hlen_new]; exact hm) = π.links[m + 1]'hm := by
          simp only [newLinks]
          rw [List.getElem_append_left (by rw [hlen_take]; exact hm1), List.getElem_take]
        rw [h2]; exact π.adj_ne m hm
      · have hm_eq : m + 1 = k := by omega
        have h2 : (newLinks[m + 1]'(by rw [hlen_new]; exact hm)).dir =
            (π.links[m + 1]'hm).dir := by
          simp only [newLinks]
          rw [List.getElem_append_right (by rw [hlen_take]; omega)]
          have h0 : m + 1 - (π.links.take k).length = 0 := by rw [hlen_take]; omega
          simp only [h0, List.getElem_singleton, newLast]
          have hget : π.links[m + 1]'hm = lastL := by congr 1
          rw [hget, hlast_dir]
        rw [h2]; exact π.adj_ne m hm }
  have hne_new : π_new.links ≠ [] := by
    intro h0; have hlen0 := congrArg List.length h0
    change newLinks.length = 0 at hlen0; omega
  have hlast_new : π_new.lastDir hne_new = c_a := by
    rw [COrientedPath.lastDir_eq_getLast]; simp [π_new, newLinks, newLast]
  have hend_new : π_new.endpoint = ei.point u := by
    rw [COrientedPath.endpoint_eq_add_displacement]
    simp only [π_new, newLinks, COrientedPath.linksDisplacement_append,
      COrientedPath.linksDisplacement_cons, COrientedPath.linksDisplacement_nil, add_zero,
      ← add_assoc, newLast]
    rw [← COrientedPath.vertex_eq_add_take, hq_v]
  rw [inst.reachableIn_iff]
  refine ⟨π_new, hstart, hend_new, by change newLinks.length = inst.minLinkDist i hi2; omega,
    (COrientedPath.visitsInOrder_iff _ _).2 ?_, hne_new, hlast_new⟩
  let pos_new : Fin i → COrientedPath.PathPos π_new := fun j ↦
    if hj : j.1 < i - 1 then
      have hidx_lt : (pos j).idx < π_new.links.length := by
        rw [show π_new.links.length = π.links.length from hlen_new]
        exact (pos j).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by
          change π.links.length = 0 at h0; omega)
      { idx := (pos j).idx
        param := (pos j).param
        idx_bound := Or.inl hidx_lt
        param_nonneg := (pos j).param_nonneg
        param_le := fun h' ↦ by
          have hidx_lt_orig : (pos j).idx < π.links.length := by
            change (pos j).idx < newLinks.length at h'; omega
          by_cases hjk : (pos j).idx < k
          · have hget : π_new.links[(pos j).idx]'h' = π.links[(pos j).idx]'hidx_lt_orig := by
              simp only [π_new, newLinks]
              rw [List.getElem_append_left (by rw [hlen_take]; exact hjk), List.getElem_take]
            rw [hget]; exact (pos j).param_le hidx_lt_orig
          · have hjeq : (pos j).idx = k := by omega
            have hget : π_new.links[(pos j).idx]'h' = newLast := by
              simp only [π_new, newLinks]
              rw [List.getElem_append_right (by rw [hlen_take]; omega)]
              have h0 : (pos j).idx - (π.links.take k).length = 0 := by rw [hlen_take]; omega
              simp only [h0, List.getElem_singleton]
            rw [hget]
            exact ht_ge_prev ⟨j.1, hj⟩ hjeq
        param_zero_of_empty := fun h0 ↦ by
          change newLinks.length = 0 at h0; omega }
    else
      π_new.endPos
  refine ⟨pos_new, ?_, ?_⟩
  · intro j₁ j₂ hj
    by_cases h1 : j₁.1 < i - 1
    · by_cases h2 : j₂.1 < i - 1
      · simp only [pos_new, h1, h2, ↓reduceDIte]
        have := (COrientedPath.PathPos.le_iff _ _).1 (hm j₁ j₂ hj)
        rw [COrientedPath.PathPos.le_iff]; exact this
      · simp only [pos_new, h1, h2, ↓reduceDIte]
        exact COrientedPath.PathPos.le_endPos _
    · by_cases h2 : j₂.1 < i - 1
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · simp only [pos_new, h1, h2, ↓reduceDIte]
        exact COrientedPath.PathPos.le_refl _
  · intro j
    by_cases hj : j.1 < i - 1
    · simp only [pos_new, hj, ↓reduceDIte]
      have hidx_lt : (pos j).idx < π.links.length :=
        (pos j).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by change π.links.length = 0 at h0; omega)
      have hidx_lt' : (pos j).idx < π_new.links.length := by
        rwa [show π_new.links.length = _ from hlen_new]
      rw [COrientedPath.evalPos_of_lt _ hidx_lt', COrientedPath.vertex_eq_add_take]
      have htake_eq : π_new.links.take (pos j).idx = π.links.take (pos j).idx := by
        simp only [π_new, newLinks]
        rw [List.take_append_of_le_length (by rw [hlen_take]; omega), List.take_take,
          Nat.min_eq_left (by omega)]
      have hdir_eq : (π_new.links[(pos j).idx]'hidx_lt').dir =
          (π.links[(pos j).idx]'hidx_lt).dir := by
        by_cases hjk : (pos j).idx < k
        · simp only [π_new, newLinks]
          rw [List.getElem_append_left (by rw [hlen_take]; exact hjk), List.getElem_take]
        · have hjeq : (pos j).idx = k := by omega
          simp only [π_new, newLinks]
          rw [List.getElem_append_right (by rw [hlen_take]; omega)]
          have h0 : (pos j).idx - (π.links.take k).length = 0 := by rw [hlen_take]; omega
          simp only [h0, List.getElem_singleton, newLast]
          have hget : π.links[(pos j).idx]'hidx_lt = lastL := by congr 1
          rw [hget, hlast_dir]
      have hev_eq : π_new.start + COrientedPath.linksDisplacement (π_new.links.take (pos j).idx) +
          (pos j).param • (π_new.links[(pos j).idx]'hidx_lt').dir = π.evalPos (pos j) := by
        rw [htake_eq, hdir_eq, COrientedPath.evalPos_of_lt (pos j) hidx_lt,
          COrientedPath.vertex_eq_add_take]
      rw [hev_eq]; exact hmem j
    · simp only [pos_new, hj, ↓reduceDIte]
      rw [COrientedPath.evalPos_endPos, hend_new]
      have hseg : inst.prefixSegs i hi2 j = ei := by
        rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
      rw [hseg]
      exact (ei.mem_toSet_iff).2 ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩

/-- **Claim 4 (general subset & intermediate-merge form)**
(`main.tex:541-544`, ):
assuming `c_j ∈ {c_{a-1}, c_a, c_{a+1}}`, `e.toSet ⊆ Δ_{a₀}`, any list `D_list` of additional
`(c_d, a_d)` with `c_d ∈ C`, any list `A_plus` of non-parallel `(c_b, b)` pairs on `e`, and any
list `H_plus` of intervals on `e` (for `I^+(e_i, -c_j)`), the `IntervalList` covering the
union with `e'` has cardinality at most `H_plus.length + 2`. -/
public theorem claim4_intervalList_bound {e e' : OrientedSegment C}
    {c_a c_j : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hadj : c_j = C.cwPrev c_a ∨ c_j = c_a ∨ c_j = C.cwNext c_a)
    {a₀ : Set Plane} (he_sub : e.toSet ⊆ deltaRegion C a₀ c_a)
    (D_list : List (Plane × SubInterval e.len))
    (hD_ok : ∀ d ∈ D_list, d.1 ∈ C.dirs)
    (A_plus : List (Plane × SubInterval e.len))
    (hA_ok : ∀ cb ∈ A_plus, cb.1 ∈ C.dirs ∧ cb.1 ≠ c_j ∧ cb.1 ≠ -c_j)
    (H_plus : List (SubInterval e.len))
    (il : IntervalList e'.len)
    (hil : il.unionSet e' =
      (deltaRegion C a₀ c_a ∪
       (⋃ d ∈ D_list, deltaRegion C (d.2.toSet e) d.1) ∪
       (⋃ cb ∈ A_plus, psi (cb.2.toSet e) cb.1 c_j) ∪
       (⋃ h ∈ H_plus, psi (h.toSet e) (-c_j) c_j)) ∩ e'.toSet) :
    il.card ≤ H_plus.length + 2 := by
  let U : Set Plane := deltaRegion C a₀ c_a ∪
    (⋃ d ∈ D_list, deltaRegion C (d.2.toSet e) d.1) ∪
    (⋃ cb ∈ A_plus, psi (cb.2.toSet e) cb.1 c_j)
  have hU_compl_conv : Convex ℝ Uᶜ := by
    have hEq : Uᶜ = (deltaRegion C a₀ c_a)ᶜ ∩
        (⋂ d ∈ D_list, (deltaRegion C (d.2.toSet e) d.1)ᶜ) ∩
        (⋂ cb ∈ A_plus, (deltaRegion C a₀ c_a ∪ psi (cb.2.toSet e) cb.1 c_j)ᶜ) := by
      ext p
      simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_iInter, not_or, not_exists, exists_prop, not_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun cb hcb ↦ ⟨h1, h3 cb hcb⟩⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun cb hcb ↦ (h3 cb hcb).2⟩⟩
    rw [hEq]
    refine ((convex_compl_deltaRegion hca).inter ?_).inter ?_
    · exact convex_iInter fun d ↦ convex_iInter fun hd ↦ convex_compl_deltaRegion (hD_ok d hd)
    · exact convex_iInter fun cb ↦ convex_iInter fun hcb ↦ by
        obtain ⟨hcb_dir, hne1, hne2⟩ := hA_ok cb hcb
        have hdet : det2 cb.1 c_j ≠ 0 := by
          intro h0
          rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem cb.1 hcb_dir) (C.unit_mem c_j hcj) h0
            with he | he
          · exact hne1 he.symm
          · exact hne2 (neg_eq_iff_eq_neg.1 he.symm)
        exact convex_compl_delta_union_psi hca hadj hdet
          (Set.Subset.trans (cb.2.toSet_subset e) he_sub)
  have hcard := il.card_le_of_internal_hits e' (H_plus.map fun h ↦ psi (h.toSet e) (-c_j) c_j)
    (fun s hs ↦ by
      obtain ⟨h, _, rfl⟩ := List.mem_map.1 hs
      exact convex_psi (h.convex_toSet e) (-c_j) c_j)
    (fun s hs p ⟨hps, hpe'⟩ ↦ by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hs
      rw [hil]
      exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨h, hh, hps⟩), hpe'⟩)
    (fun x₁ x₂ x₃ hx1_0 hx12 hx23 hx3_L hx1 hx3 hx2 ↦ by
      have hx1_notU : e'.point x₁ ∈ Uᶜ := fun hU ↦ by
        apply hx1; rw [hil]
        exact ⟨Or.inl hU, (e'.mem_toSet_iff).2 ⟨x₁, ⟨hx1_0, by linarith⟩, rfl⟩⟩
      have hx3_notU : e'.point x₃ ∈ Uᶜ := fun hU ↦ by
        apply hx3; rw [hil]
        exact ⟨Or.inl hU, (e'.mem_toSet_iff).2 ⟨x₃, ⟨by linarith, hx3_L⟩, rfl⟩⟩
      have hx2_notU : e'.point x₂ ∈ Uᶜ := by
        have hdiff : 0 < x₃ - x₁ := by linarith
        let α := (x₃ - x₂) / (x₃ - x₁)
        let β := (x₂ - x₁) / (x₃ - x₁)
        have hpt : e'.point x₂ = α • e'.point x₁ + β • e'.point x₃ := by
          ext i
          simp only [OrientedSegment.point_eq_add_smul, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, α, β]
          field_simp [ne_of_gt hdiff]; ring
        rw [hpt]
        exact hU_compl_conv hx1_notU hx3_notU (div_nonneg (by linarith) (le_of_lt hdiff))
          (div_nonneg (by linarith) (le_of_lt hdiff))
          (by dsimp only [α, β]; rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hdiff)])
      have hx2' := hx2; rw [hil] at hx2'
      rcases hx2'.1 with hU | hH
      · exact absurd hU hx2_notU
      · obtain ⟨h, hh, hph⟩ := Set.mem_iUnion₂.1 hH
        exact ⟨psi (h.toSet e) (-c_j) c_j, List.mem_map.2 ⟨h, hh, rfl⟩, x₂, ⟨hx12, hx23⟩, hph⟩)
  simpa only [List.length_map] using hcard

end Papers.arxiv_2302_06776
