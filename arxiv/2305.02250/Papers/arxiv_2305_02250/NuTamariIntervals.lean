module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_02250.NuTreeShapes

/-!
# Classification of Linear Intervals in the Classical $\nu$-Tamari Lattice

Formalizes the backward classification and nontrivial linear-interval characterization of
Section 3.3 of Ceballos and Chenevière, *"On linear intervals in the alt $\nu$-Tamari lattices"*
(`arXiv:2305.02250v1`), on `Combinatorics.NuTreeTamari ν`:

- **Height-$1$ and height-$2$ classification (`covBy_iff_isNuTreeLeftInterval_one`,
  `covBy_iff_isNuTreeRightInterval_one`, `nuTreeTamari_isLinearInterval_two_iff`)**: proves that
  every cover is both a left and a right interval of length `1`, and characterizes length-`2` linear
  intervals via the four height-$2$ cases (left, right, pentagon, square) with explicit pentagon
  and square counterexample witnesses (`nuTreeTamari_pentagon_witness`,
  `nuTreeTamari_square_witness`).
- **General nontrivial classification (`nuTreeTamari_isLinearInterval_iff`)**: proves that for any
  `1 ≤ ℓ`, `[x, y]` is a linear interval of length `ℓ` in `NuTreeTamari ν` iff it is a left
  interval or a right interval of length `ℓ`.

## Main declarations

- `Papers.arxiv_2305_02250.covBy_iff_isNuTreeLeftInterval_one`,
  `Papers.arxiv_2305_02250.covBy_iff_isNuTreeRightInterval_one`,
  `Papers.arxiv_2305_02250.nuTreeTamari_isLinearInterval_two_iff`,
  `Papers.arxiv_2305_02250.nuTreeTamari_pentagon_witness`,
  `Papers.arxiv_2305_02250.nuTreeTamari_square_witness`,
  `Papers.arxiv_2305_02250.nuTreeTamari_isLinearInterval_iff`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`): Section 3.3
 (`covBy_iff_isNuTreeLeftInterval_one`,
`covBy_iff_isNuTreeRightInterval_one`, `nuTreeTamari_isLinearInterval_two_iff`,
`nuTreeTamari_pentagon_witness`, `nuTreeTamari_square_witness`,
`nuTreeTamari_isLinearInterval_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

/-! ### Height-$1$, Height-$2$, and General Linear-Interval Classification in `NuTreeTamari` -/

section NuTreeLinearClassification

private lemma mem_rectFinset_nw {p r u : ℕ × ℕ} (hx : p.1 ≤ r.1) (hy : r.2 ≤ p.2) :
    u ∈ rectFinset p r ↔ p.1 ≤ u.1 ∧ u.1 ≤ r.1 ∧ r.2 ≤ u.2 ∧ u.2 ≤ p.2 := by
  rw [mem_rectFinset, min_eq_left hx, max_eq_right hx, min_eq_right hy, max_eq_left hy]

/-- Covering relations in `NuTreeTamari ν` coincide with left intervals of length `1`. -/
theorem covBy_iff_isNuTreeLeftInterval_one {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} :
    x ⋖ y ↔ IsNuTreeLeftInterval x y 1 := by
  rw [NuTreeTamari.covBy_iff, rotationStep_iff_exists_stepAt]
  constructor
  · rintro ⟨q₀, p₀, r₀, hp₀, hq₀, hr₀, hpx, hpy, hry, hrx, hrect, hy⟩
    refine ⟨le_rfl, ![q₀, r₀], ![x.tree, y.tree],
      fun k ↦ by fin_cases k <;> assumption,
      fun k ↦ by fin_cases k <;> [rfl; exact hry],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun u huT huy hux1 hux2 ↦ ?_, rfl, rfl, fun m ↦ ?_⟩
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at huy hux1
      have hlast : (![q₀, r₀] (Fin.last 1)).1 = r₀.1 := rfl
      rw [hlast] at hux2
      have hmem : u ∈ x.tree.nodes ∩ rectFinset p₀ r₀ :=
        mem_inter.mpr ⟨huT, (mem_rectFinset_nw (by omega) (by omega)).mpr
          ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect hmem) with rfl | h
      · omega
      · rcases mem_insert.mp h with rfl | h
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · rw [mem_singleton] at h; subst h; exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
    · fin_cases m; exact ⟨p₀, r₀, hp₀, hq₀, hr₀, hpx, hpy, hry, hrx, hrect, hy⟩
  · intro h; exact (rotationStep_iff_exists_stepAt x.tree y.tree).mp
      (NuTreeTamari.covBy_iff.mp (Order.isLinearInterval_one_iff.mp h.isLinearInterval))

/-- Covering relations in `NuTreeTamari ν` coincide with right intervals of length `1`. -/
theorem covBy_iff_isNuTreeRightInterval_one {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} :
    x ⋖ y ↔ IsNuTreeRightInterval x y 1 := by
  rw [NuTreeTamari.covBy_iff, rotationStep_iff_exists_stepAt]
  constructor
  · rintro ⟨q₀, p₀, r₀, hp₀, hq₀, hr₀, hpx, hpy, hry, hrx, hrect, hy⟩
    refine ⟨le_rfl, ![q₀, p₀], ![x.tree, y.tree],
      fun k ↦ by fin_cases k <;> assumption,
      fun k ↦ by fin_cases k <;> [rfl; exact hpx],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun u huT hux huy1 huy2 ↦ ?_, rfl, rfl, fun m ↦ ?_⟩
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hux huy1
      have hlast : (![q₀, p₀] (Fin.last 1)).2 = p₀.2 := rfl
      rw [hlast] at huy2
      have hmem : u ∈ x.tree.nodes ∩ rectFinset p₀ r₀ :=
        mem_inter.mpr ⟨huT, (mem_rectFinset_nw (by omega) (by omega)).mpr
          ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect hmem) with rfl | h
      · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
      · rcases mem_insert.mp h with rfl | h
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · rw [mem_singleton] at h; subst h; omega
    · fin_cases m; exact ⟨p₀, r₀, hp₀, hq₀, hr₀, hpx, hpy, hry, hrx, hrect, hy⟩
  · intro h; exact (rotationStep_iff_exists_stepAt x.tree y.tree).mp
      (NuTreeTamari.covBy_iff.mp (Order.isLinearInterval_one_iff.mp h.isLinearInterval))

private lemma isTreeHeightVec_update_of_two {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T₀ T₂ : NuTree ν} {c₁ c₂ : Fin (NuPath.eastCount ν)} (hle02 : T₀.heightVec ≤ T₂.heightVec)
    (hout : ∀ x : Fin (NuPath.eastCount ν), x ≠ c₁ → x ≠ c₂ → T₂.heightVec x = T₀.heightVec x)
    (hguard : c₁ < c₂ → IsFerrersPoint ν (c₂.1 + 1, T₀.heightVec c₁) →
      T₂.heightVec c₂ ≤ T₀.heightVec c₁) :
    IsTreeHeightVec ν (Function.update T₀.heightVec c₂ (T₂.heightVec c₂)) := by
  set h' := Function.update T₀.heightVec c₂ (T₂.heightVec c₂)
  refine ⟨fun x ↦ ?_, fun x₁ x₂ hx hfer ↦ ?_⟩
  · by_cases hxc : x = c₂
    · rw [hxc]; simpa [h'] using T₂.isTreeHeightVec.1 c₂
    · simpa [h', hxc] using T₀.isTreeHeightVec.1 x
  · by_cases hx1c2 : x₁ = c₂
    · subst hx1c2; have hx2_ne : x₂ ≠ x₁ := hx.ne'
      simp only [h', Function.update_self, Function.update_of_ne hx2_ne] at hfer ⊢
      exact (hle02 x₂).trans (T₂.isTreeHeightVec.2 x₁ x₂ hx hfer)
    · by_cases hx2c2 : x₂ = c₂
      · subst hx2c2
        simp only [h', Function.update_self, Function.update_of_ne hx1c2] at hfer ⊢
        by_cases hx1c1 : x₁ = c₁
        · subst hx1c1; exact hguard hx hfer
        · rw [← hout x₁ hx1c1 hx1c2] at hfer ⊢
          exact T₂.isTreeHeightVec.2 x₁ x₂ hx hfer
      · simp only [h', Function.update_of_ne hx1c2, Function.update_of_ne hx2c2] at hfer ⊢
        exact T₀.isTreeHeightVec.2 x₁ x₂ hx hfer

/-- Height-$2$ linear-interval classification in `NuTreeTamari ν`: `[x, y]` is a linear interval of
length `2` iff it is either a left interval or a right interval of length `2`. -/
theorem nuTreeTamari_isLinearInterval_two_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (x y : NuTreeTamari ν) :
    Order.IsLinearInterval x y 2 ↔
      IsNuTreeLeftInterval x y 2 ∨ IsNuTreeRightInterval x y 2 := by
  refine ⟨fun hlin ↦ ?_, fun h ↦ h.elim (·.isLinearInterval) (·.isLinearInterval)⟩
  obtain ⟨w, hcov1, hcov2, huniq⟩ := Order.isLinearInterval_two_iff.mp hlin
  obtain ⟨q₀, hstep1⟩ := (rotationStep_iff_exists_stepAt x.tree w.tree).mp
    (NuTreeTamari.covBy_iff.mp hcov1)
  obtain ⟨q₁, hstep2⟩ := (rotationStep_iff_exists_stepAt w.tree y.tree).mp
    (NuTreeTamari.covBy_iff.mp hcov2)
  obtain ⟨hq₀_rot, c₁, hr₀_mem, hp₀_mem, hq₀_lt_c₁, hc₁_0, hc₁_lt, hrect₀, hc₁_other, hw_nodes⟩ :=
    hstep1.heightVec_spec
  obtain ⟨hq₁_rot, c₂, hr₁_mem, hp₁_mem, hq₁_lt_c₂, hc₂_1, hc₂_lt, hrect₁, hc₂_other, hy_nodes⟩ :=
    hstep2.heightVec_spec
  set y₁ := w.tree.heightVec c₁
  set y₂ := y.tree.heightVec c₂
  have hle02 : x.tree.heightVec ≤ y.tree.heightVec :=
    (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hlin.le)
  have hout02 : ∀ u : Fin (NuPath.eastCount ν), u ≠ c₁ → u ≠ c₂ →
      y.tree.heightVec u = x.tree.heightVec u := fun u hu1 hu2 ↦
    (hc₂_other u hu2).trans (hc₁_other u hu1)
  have hnot_bypass : c₁ ≠ c₂ → ¬ IsTreeHeightVec ν (Function.update x.tree.heightVec c₂ y₂) :=
    fun hc_ne hh' ↦ by
      let z' : NuTreeTamari ν := ⟨NuTree.ofHeightVec _ hh'⟩
      have hz'_hv : z'.tree.heightVec = Function.update x.tree.heightVec c₂ y₂ :=
        NuTree.heightVec_ofHeightVec _ hh'
      have hx_c2 : x.tree.heightVec c₂ = q₁.2 := (hc₁_other c₂ hc_ne.symm).symm.trans hc₂_1
      have hy_c1 : y.tree.heightVec c₁ = y₁ := hc₂_other c₁ hc_ne
      have hxz' : x < z' := lt_of_le_of_ne
        (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun u ↦ by
          rw [hz'_hv]; by_cases h : u = c₂
          · subst h; rw [Function.update_self, hx_c2]; exact hc₂_lt.le
          · rw [Function.update_of_ne h]))
        fun heq ↦ by
          have hv := congrArg (fun v : NuTreeTamari ν ↦ v.tree.heightVec c₂) heq
          rw [hz'_hv, Function.update_self, hx_c2] at hv; omega
      have hz'y : z' < y := lt_of_le_of_ne
        (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun u ↦ by
          rw [hz'_hv]; by_cases h2 : u = c₂
          · subst h2; rw [Function.update_self]
          · rw [Function.update_of_ne h2]
            by_cases h1 : u = c₁
            · subst h1; rw [hy_c1, hc₁_0]; exact hc₁_lt.le
            · rw [hout02 u h1 h2]))
        fun heq ↦ by
          have hv := congrArg (fun v : NuTreeTamari ν ↦ v.tree.heightVec c₁) heq
          rw [hz'_hv, Function.update_of_ne hc_ne, hc₁_0, hy_c1] at hv; omega
      have hzw := huniq z' hxz' hz'y
      have hv := congrArg (fun v : NuTreeTamari ν ↦ v.tree.heightVec c₂) hzw
      rw [hz'_hv, Function.update_self, hc₂_1] at hv; omega
  rcases lt_trichotomy c₁ c₂ with hlt12 | rfl | hgt12
  · have hfer_and : IsFerrersPoint ν (c₂.1 + 1, q₀.2) ∧ q₀.2 < y₂ := by
      by_contra hnot
      refine hnot_bypass hlt12.ne (isTreeHeightVec_update_of_two hle02 hout02 fun _ hf ↦ ?_)
      rw [hc₁_0] at hf ⊢
      have hle_y : y₂ ≤ q₀.2 := not_lt.mp fun hlt ↦ hnot ⟨hf, hlt⟩
      exact hle_y
    have hq₁_le_q₀ : q₁.2 ≤ q₀.2 := by
      have hx_c2 : x.tree.heightVec c₂ = q₁.2 := (hc₁_other c₂ hlt12.ne').symm.trans hc₂_1
      have := x.tree.isTreeHeightVec.2 c₁ c₂ hlt12 (hc₁_0 ▸ hfer_and.1)
      omega
    have hq₁_fst_le : q₁.1 ≤ c₁.1 + 1 := by
      by_contra hgt; push Not at hgt
      have hp₁_x : (q₁.1, y₂) ∈ x.tree.nodes := by
        have h := hp₁_mem; rw [hw_nodes, mem_insert, mem_erase] at h
        exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
      have hq₁_x : q₁ ∈ x.tree.nodes := by
        have h := hq₁_rot.1; rw [hw_nodes, mem_insert, mem_erase] at h
        exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
      have hr₁_x : (c₂.1 + 1, q₁.2) ∈ x.tree.nodes := by
        have h := hr₁_mem; rw [hw_nodes, mem_insert, mem_erase] at h
        exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
      have hrect_x : x.tree.nodes ∩ rectFinset (q₁.1, y₂) (c₂.1 + 1, q₁.2) ⊆
          {(q₁.1, y₂), q₁, (c₂.1 + 1, q₁.2)} := fun u hu ↦ by
        rcases mem_inter.mp hu with ⟨huX, hur⟩
        have hne_q0 : u ≠ q₀ := fun e ↦ by
          subst e; rw [mem_rectFinset] at hur; omega
        have huW : u ∈ w.tree.nodes := by
          rw [hw_nodes]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne_q0, huX⟩)
        exact hrect₁ (mem_inter.mpr ⟨huW, hur⟩)
      let T' := x.tree.rotateNW hp₁_x hq₁_x hr₁_x rfl hc₂_lt rfl hq₁_lt_c₂ hrect_x
      obtain ⟨hhv1, hhv2, _, _⟩ :=
        x.tree.heightVec_rotateNW hp₁_x hq₁_x hr₁_x rfl hc₂_lt rfl hq₁_lt_c₂ hrect_x
      have heq_hv : T'.heightVec = Function.update x.tree.heightVec c₂ y₂ := funext fun u ↦ by
        by_cases huc : u = c₂
        · subst huc; rw [Function.update_self]; exact hhv2
        · rw [Function.update_of_ne huc]
          exact hhv1 u fun e ↦ huc (Fin.ext (by omega))
      exact hnot_bypass hlt12.ne (heq_hv ▸ T'.isTreeHeightVec)
    have hr₀_w : (c₁.1 + 1, q₀.2) ∈ w.tree.nodes := by
      rw [hw_nodes]; exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e ↦ by have := congrArg Prod.fst e; omega, hr₀_mem⟩)
    have hq₁_snd_eq : q₁.2 = q₀.2 := by
      rcases eq_or_lt_of_le hq₁_le_q₀ with heq | hlt_y
      · exact heq
      · exfalso
        rcases eq_or_lt_of_le hq₁_fst_le with hfst_eq | hfst_lt
        · have hmem : (c₁.1 + 1, q₀.2) ∈
              w.tree.nodes ∩ rectFinset (q₁.1, y₂) (c₂.1 + 1, q₁.2) :=
            mem_inter.mpr ⟨hr₀_w, mem_rectFinset.mpr
              ⟨by omega, by omega, by omega, by omega⟩⟩
          rcases mem_insert.mp (hrect₁ hmem) with h | h
          · have := congrArg Prod.snd h; omega
          · rcases mem_insert.mp h with h | h
            · have := congrArg Prod.snd h; omega
            · rw [mem_singleton] at h; have := congrArg Prod.fst h; omega
        · have hq₁_x : q₁ ∈ x.tree.nodes := by
            have h := hq₁_rot.1; rw [hw_nodes, mem_insert, mem_erase] at h
            exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
          have hincomp : NuIncompatible ν q₁ (c₁.1 + 1, q₀.2) := by
            rw [nuIncompatible_iff_corners (x.tree.mem_ferrersFinset hq₁_x)
              (x.tree.mem_ferrersFinset hr₀_mem)]
            refine ⟨Or.inl ⟨hfst_lt, hlt_y⟩, ?_⟩
            rw [max_eq_right hfst_lt.le, min_eq_left hlt_y.le]
            exact (Combinatorics.mem_ferrersFinset.mp
              (w.tree.mem_ferrersFinset hr₁_mem)).mono_left (by omega)
          exact x.tree.compatible hq₁_x hr₀_mem hincomp
    have hq₁_er : q₁ ∈ x.tree.nodes.erase q₀ := by
      have h := hq₁_rot.1; rw [hw_nodes, mem_insert] at h
      exact h.resolve_left fun e ↦ by have := congrArg Prod.snd e; omega
    rcases mem_erase.mp hq₁_er with ⟨hq₁_ne_q₀, hq₁_x⟩
    obtain ⟨hq₀_x, hq₀_lt_n, hq₀_left, _⟩ := hq₀_rot
    have hq₀_lt_q₁ : q₀.1 < q₁.1 := lt_of_le_of_ne
      (hq₀_left ▸ x.tree.leftmostCol_le ⟨q₀.2, Nat.lt_succ_of_lt hq₀_lt_n⟩ hq₁_x hq₁_snd_eq)
      fun e ↦ hq₁_ne_q₀ (Prod.ext e.symm hq₁_snd_eq)
    have hq₁_eq_r₀ : q₁ = (c₁.1 + 1, q₀.2) := by
      rcases eq_or_lt_of_le hq₁_fst_le with hfst_eq | hfst_lt
      · exact Prod.ext hfst_eq hq₁_snd_eq
      · exfalso
        have hmem : q₁ ∈ x.tree.nodes ∩ rectFinset (q₀.1, y₁) (c₁.1 + 1, q₀.2) :=
          mem_inter.mpr ⟨hq₁_x, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
        rcases mem_insert.mp (hrect₀ hmem) with h | h
        · have := congrArg Prod.snd h; omega
        · rcases mem_insert.mp h with rfl | h
          · exact hq₁_ne_q₀ rfl
          · rw [mem_singleton] at h; have := congrArg Prod.fst h; omega
    have hr₁_x : (c₂.1 + 1, q₁.2) ∈ x.tree.nodes := by
      have h := hr₁_mem; rw [hw_nodes, mem_insert, mem_erase] at h
      exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
    refine Or.inl ⟨by omega, ![q₀, q₁, (c₂.1 + 1, q₁.2)], ![x.tree, w.tree, y.tree],
      fun k ↦ by fin_cases k <;> [exact hq₀_x; exact hq₁_x; exact hr₁_x],
      fun k ↦ by fin_cases k <;> [rfl; exact hq₁_snd_eq; exact hq₁_snd_eq],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; omega,
      fun u huX huy hux1 hux2 ↦ ?_, rfl, rfl,
      fun m ↦ by fin_cases m <;> [exact hstep1; exact hstep2]⟩
    dsimp only [Matrix.cons_val_zero] at huy hux1
    have hlast : (![q₀, q₁, (c₂.1 + 1, q₁.2)] (Fin.last 2)).1 = c₂.1 + 1 := rfl
    rw [hlast] at hux2
    by_cases hle_c1 : u.1 ≤ c₁.1 + 1
    · have hmem : u ∈ x.tree.nodes ∩ rectFinset (q₀.1, y₁) (c₁.1 + 1, q₀.2) :=
        mem_inter.mpr ⟨huX, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect₀ hmem) with rfl | h
      · omega
      · rcases mem_insert.mp h with rfl | h
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · rw [mem_singleton] at h; subst h; exact mem_image.mpr ⟨1, mem_univ _, hq₁_eq_r₀⟩
    · have hu_w : u ∈ w.tree.nodes := by
        rw [hw_nodes]; exact mem_insert_of_mem (mem_erase.mpr
          ⟨fun e ↦ by subst e; omega, huX⟩)
      have hmem : u ∈ w.tree.nodes ∩ rectFinset (q₁.1, y₂) (c₂.1 + 1, q₁.2) :=
        mem_inter.mpr ⟨hu_w, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect₁ hmem) with rfl | h
      · omega
      · rcases mem_insert.mp h with rfl | h
        · exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
        · rw [mem_singleton] at h; subst h; exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
  · have hy₁_eq : y₁ = q₁.2 := hc₂_1
    have hp₀_w : (q₀.1, y₁) ∈ w.tree.nodes := by
      rw [hw_nodes]; exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e ↦ by have := congrArg Prod.snd e; omega, hp₀_mem⟩)
    obtain ⟨hq₁_w, hq₁_lt_n, hq₁_left, _⟩ := hq₁_rot
    have hq₁_le_q₀ : q₁.1 ≤ q₀.1 := by
      have := w.tree.leftmostCol_le ⟨q₁.2, Nat.lt_succ_of_lt hq₁_lt_n⟩ hp₀_w hy₁_eq
      rw [← hq₁_left] at this; exact this
    have hq₁_eq_p₀ : q₁ = (q₀.1, y₁) := by
      rcases eq_or_lt_of_le hq₁_le_q₀ with hfst_eq | hfst_lt
      · exact Prod.ext hfst_eq hy₁_eq.symm
      · exfalso
        have hmem : (q₀.1, y₁) ∈ w.tree.nodes ∩ rectFinset (q₁.1, y₂) (c₁.1 + 1, q₁.2) :=
          mem_inter.mpr ⟨hp₀_w, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
        rcases mem_insert.mp (hrect₁ hmem) with h | h
        · have := congrArg Prod.snd h; omega
        · rcases mem_insert.mp h with h | h
          · have := congrArg Prod.fst h; omega
          · rw [mem_singleton] at h; have := congrArg Prod.fst h; omega
    have hq₁_x : q₁ ∈ x.tree.nodes := hq₁_eq_p₀ ▸ hp₀_mem
    have hp₁_x : (q₁.1, y₂) ∈ x.tree.nodes := by
      have h := hp₁_mem; rw [hw_nodes, mem_insert, mem_erase] at h
      exact (h.resolve_left fun e ↦ by have := congrArg Prod.fst e; omega).2
    have hq₁_fst : q₁.1 = q₀.1 := by rw [hq₁_eq_p₀]
    refine Or.inr ⟨by omega, ![q₀, q₁, (q₁.1, y₂)], ![x.tree, w.tree, y.tree],
      fun k ↦ by fin_cases k <;> [exact hq₀_rot.1; exact hq₁_x; exact hp₁_x],
      fun k ↦ by fin_cases k <;> [rfl; exact hq₁_fst; exact hq₁_fst],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact hc₁_lt.trans_eq hy₁_eq
        · exact hc₁_lt.trans (hy₁_eq.symm ▸ hc₂_lt)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact hc₂_lt
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide),
      fun u huX hux huy1 huy2 ↦ ?_, rfl, rfl,
      fun m ↦ by fin_cases m <;> [exact hstep1; exact hstep2]⟩
    dsimp only [Matrix.cons_val_zero] at hux huy1
    have hlast : (![q₀, q₁, (q₁.1, y₂)] (Fin.last 2)).2 = y₂ := rfl
    rw [hlast] at huy2
    by_cases hle_y1 : u.2 ≤ y₁
    · have hmem : u ∈ x.tree.nodes ∩ rectFinset (q₀.1, y₁) (c₁.1 + 1, q₀.2) :=
        mem_inter.mpr ⟨huX, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect₀ hmem) with rfl | h
      · exact mem_image.mpr ⟨1, mem_univ _, hq₁_eq_p₀⟩
      · rcases mem_insert.mp h with rfl | h
        · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
        · rw [mem_singleton] at h; subst h; omega
    · have hu_w : u ∈ w.tree.nodes := by
        rw [hw_nodes]; exact mem_insert_of_mem (mem_erase.mpr
          ⟨fun e ↦ by subst e; omega, huX⟩)
      have hmem : u ∈ w.tree.nodes ∩ rectFinset (q₁.1, y₂) (c₁.1 + 1, q₁.2) :=
        mem_inter.mpr ⟨hu_w, mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩⟩
      rcases mem_insert.mp (hrect₁ hmem) with rfl | h
      · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
      · rcases mem_insert.mp h with rfl | h
        · omega
        · rw [mem_singleton] at h; subst h; omega
  · exact (hnot_bypass hgt12.ne' (isTreeHeightVec_update_of_two hle02 hout02
      fun hlt _ ↦ (hlt.not_gt hgt12).elim)).elim

private lemma prefixSum_110_fin (y : Fin 3) :
    TauCeti.prefixSum (y.1 + 1) ![1, 1, 0] = ![1, 2, 2] y := by
  fin_cases y <;> (rw [TauCeti.prefixSum_def]; decide)

private lemma eastCount_110 : NuPath.eastCount ![1, 1, 0] = 2 := by
  rw [NuPath.eastCount_def]; decide

private lemma eastCount_120 : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma fin_ec110_cases (i : Fin (NuPath.eastCount ![1, 1, 0])) :
    i = ⟨0, by rw [eastCount_110]; decide⟩ ∨
      i = ⟨1, by rw [eastCount_110]; decide⟩ := by
  have hi : i.1 < 2 := lt_of_lt_of_eq i.isLt eastCount_110
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1 <;> [exact Or.inl (Fin.ext h0);
    exact Or.inr (Fin.ext h1)]

private lemma fin_ec120_cases (i : Fin (NuPath.eastCount ![1, 2, 0])) :
    i = ⟨0, by rw [eastCount_120]; decide⟩ ∨
      i = ⟨1, by rw [eastCount_120]; decide⟩ ∨
      i = ⟨2, by rw [eastCount_120]; decide⟩ := by
  have hi : i.1 < 3 := lt_of_lt_of_eq i.isLt eastCount_120
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h1 | h2
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Fin.ext h2))

private lemma exists_nuTreeTamari_of_heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (h : Fin (NuPath.eastCount ν) → ℕ) (hh : IsTreeHeightVec ν h) :
    ∃ t : NuTreeTamari ν, t.tree.heightVec = h :=
  ⟨⟨NuTree.ofHeightVec h hh⟩, NuTree.heightVec_ofHeightVec h hh⟩

private lemma isTreeHeightVec_110_check (h : Fin (NuPath.eastCount ![1, 1, 0]) → ℕ)
    (v0 v1 : ℕ) (hv0 : h ⟨0, by rw [eastCount_110]; decide⟩ = v0)
    (hv1 : h ⟨1, by rw [eastCount_110]; decide⟩ = v1)
    (h0 : v0 ≤ 2) (h1a : 1 ≤ v1) (h1b : v1 ≤ 2) (hc : v0 = 1 → v1 ≤ 1) :
    IsTreeHeightVec ![1, 1, 0] h := by
  rw [isTreeHeightVec_iff]
  constructor
  · intro x; rw [isFerrersPoint_iff]
    rcases fin_ec110_cases x with rfl | rfl
    · rw [hv0]; rcases Nat.eq_zero_or_pos v0 with rfl | hpos
      · have hps : TauCeti.prefixSum 1 ![1, 1, 0] = 1 := prefixSum_110_fin 0
        rw [zero_add, hps]; decide
      · refine ⟨h0, ?_⟩
        rcases (by omega : v0 = 1 ∨ v0 = 2) with rfl | rfl
        · have hps : TauCeti.prefixSum 2 ![1, 1, 0] = 2 := prefixSum_110_fin 1
          rw [hps]; decide
        · have hps : TauCeti.prefixSum 3 ![1, 1, 0] = 2 := prefixSum_110_fin 2
          rw [hps]; decide
    · rw [hv1]; rcases (by omega : v1 = 1 ∨ v1 = 2) with rfl | rfl
      · have hps : TauCeti.prefixSum 2 ![1, 1, 0] = 2 := prefixSum_110_fin 1
        rw [hps]; decide
      · have hps : TauCeti.prefixSum 3 ![1, 1, 0] = 2 := prefixSum_110_fin 2
        rw [hps]; decide
  · intro x₁ x₂ hx hfer; rw [isFerrersPoint_iff] at hfer
    rcases fin_ec110_cases x₁ with rfl | rfl <;> rcases fin_ec110_cases x₂ with rfl | rfl
    · exact (lt_irrefl _ hx).elim
    · rw [hv0] at hfer; rw [hv0, hv1]
      have hnz : v0 ≠ 0 := by
        intro hzero
        rcases hfer with ⟨_, hfer⟩
        have hps : TauCeti.prefixSum 1 ![1, 1, 0] = 1 := prefixSum_110_fin 0
        rw [hzero, zero_add, hps] at hfer
        dsimp only at hfer; omega
      rcases (by omega : v0 = 1 ∨ v0 = 2) with h_one | h_two
      · rw [h_one]; exact hc h_one
      · omega
    · exact (by change 1 < 0 at hx; omega : False).elim
    · exact (lt_irrefl _ hx).elim

private lemma isTreeHeightVec_120_check (h : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ)
    (v0 v1 v2 : ℕ) (hv0 : h ⟨0, by rw [eastCount_120]; decide⟩ = v0)
    (hv1 : h ⟨1, by rw [eastCount_120]; decide⟩ = v1)
    (hv2 : h ⟨2, by rw [eastCount_120]; decide⟩ = v2)
    (h0 : v0 ≤ 2) (h1a : 1 ≤ v1) (h1b : v1 ≤ 2) (h2a : 1 ≤ v2) (h2b : v2 ≤ 2)
    (hc1 : v0 = 1 → v1 ≤ 1 ∧ v2 ≤ 1) (hc2 : v1 = 1 → v2 ≤ 1) :
    IsTreeHeightVec ![1, 2, 0] h := by
  have hps1 : TauCeti.prefixSum 1 ![1, 2, 0] = 1 := by rw [TauCeti.prefixSum_def]; decide
  have hps2 : TauCeti.prefixSum 2 ![1, 2, 0] = 3 := by rw [TauCeti.prefixSum_def]; decide
  have hps3 : TauCeti.prefixSum 3 ![1, 2, 0] = 3 := by rw [TauCeti.prefixSum_def]; decide
  rw [isTreeHeightVec_iff]; constructor
  · intro x; rw [isFerrersPoint_iff]
    rcases fin_ec120_cases x with rfl | rfl | rfl
    · rw [hv0]; rcases Nat.eq_zero_or_pos v0 with rfl | _
      · rw [zero_add, hps1]; decide
      · refine ⟨h0, ?_⟩
        rcases (by omega : v0 = 1 ∨ v0 = 2) with rfl | rfl <;> [rw [hps2]; rw [hps3]] <;> decide
    · rw [hv1]; rcases (by omega : v1 = 1 ∨ v1 = 2) with rfl | rfl <;>
        [rw [hps2]; rw [hps3]] <;> decide
    · rw [hv2]; rcases (by omega : v2 = 1 ∨ v2 = 2) with rfl | rfl <;>
        [rw [hps2]; rw [hps3]] <;> decide
  · intro x₁ x₂ hx hfer; rw [isFerrersPoint_iff] at hfer
    have hx₁ : x₁.1 < 3 := lt_of_lt_of_eq x₁.isLt eastCount_120
    have hx₂ : x₂.1 < 3 := lt_of_lt_of_eq x₂.isLt eastCount_120
    have hlt : x₁.1 < x₂.1 := hx
    rcases (by omega : (x₁.1 = 0 ∧ x₂.1 = 1) ∨ (x₁.1 = 0 ∧ x₂.1 = 2) ∨
        (x₁.1 = 1 ∧ x₂.1 = 2)) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have ex1 : x₁ = ⟨0, by rw [eastCount_120]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨1, by rw [eastCount_120]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2; rw [hv0] at hfer; rw [hv0, hv1]
      have hnz : v0 ≠ 0 := fun hz ↦ by rw [hz, zero_add, hps1] at hfer; dsimp only at hfer; omega
      rcases (by omega : v0 = 1 ∨ v0 = 2) with h_one | _
      · rw [h_one]; exact (hc1 h_one).1
      · omega
    · have ex1 : x₁ = ⟨0, by rw [eastCount_120]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨2, by rw [eastCount_120]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2; rw [hv0] at hfer; rw [hv0, hv2]
      have hnz : v0 ≠ 0 := fun hz ↦ by rw [hz, zero_add, hps1] at hfer; dsimp only at hfer; omega
      rcases (by omega : v0 = 1 ∨ v0 = 2) with h_one | _
      · rw [h_one]; exact (hc1 h_one).2
      · omega
    · have ex1 : x₁ = ⟨1, by rw [eastCount_120]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨2, by rw [eastCount_120]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2; rw [hv1, hv2]
      rcases (by omega : v1 = 1 ∨ v1 = 2) with h_one | _
      · rw [h_one]; exact hc2 h_one
      · omega

/-- Explicit height-$2$ pentagon witness on `ν = ![1, 1, 0]`: `[⊥, ⊤]` in `NuTreeTamari ![1, 1, 0]`
contains a maximal chain `⊥ ⋖ z ⋖ ⊤` of length `2` (rotating `(0, 1)` then `(0, 0)` immediately
below it) while having `(Finset.Icc ⊥ ⊤).card = 5`. -/
theorem nuTreeTamari_pentagon_witness :
    ∃ z : NuTreeTamari ![1, 1, 0],
      (⊥ : NuTreeTamari ![1, 1, 0]) ⋖ z ∧ z ⋖ ⊤ ∧
        (Finset.Icc (⊥ : NuTreeTamari ![1, 1, 0]) ⊤).card = 5 := by
  let hz_vec : Fin (NuPath.eastCount ![1, 1, 0]) → ℕ := fun i ↦ if i.1 = 0 then 0 else 2
  have hhz : IsTreeHeightVec ![1, 1, 0] hz_vec :=
    isTreeHeightVec_110_check hz_vec 0 2 rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z, hz_hv⟩ := exists_nuTreeTamari_of_heightVec hz_vec hhz
  let c0 : Fin (NuPath.eastCount ![1, 1, 0]) := ⟨0, by rw [eastCount_110]; decide⟩
  let c1 : Fin (NuPath.eastCount ![1, 1, 0]) := ⟨1, by rw [eastCount_110]; decide⟩
  have hbot_hv : ∀ i : Fin (NuPath.eastCount ![1, 1, 0]),
      (⊥ : NuTreeTamari ![1, 1, 0]).tree.heightVec i = if i.1 = 0 then 0 else 1 := fun i ↦ by
    rw [NuTreeTamari.tree_bot, NuTree.heightVec_botTree]
    rcases fin_ec110_cases i with rfl | rfl
    · have hps : TauCeti.prefixSum 1 ![1, 1, 0] = 1 := prefixSum_110_fin 0
      have hle : botHeightVec ![1, 1, 0] ⟨0, by rw [eastCount_110]; decide⟩ ≤ 0 :=
        botHeightVec_le_of_isFerrersPoint
          (by rw [isFerrersPoint_iff]; change 0 ≤ 2 ∧ 0 + 1 ≤ TauCeti.prefixSum 1 ![1, 1, 0]
              rw [hps]; decide)
      simpa using Nat.le_zero.mp hle
    · have hps2 : TauCeti.prefixSum 2 ![1, 1, 0] = 2 := prefixSum_110_fin 1
      have hle : botHeightVec ![1, 1, 0] ⟨1, by rw [eastCount_110]; decide⟩ ≤ 1 :=
        botHeightVec_le_of_isFerrersPoint
          (by rw [isFerrersPoint_iff]; change 1 ≤ 2 ∧ 1 + 1 ≤ TauCeti.prefixSum 2 ![1, 1, 0]
              rw [hps2]; decide)
      have hfer := isFerrersPoint_botHeightVec ![1, 1, 0] ⟨1, by rw [eastCount_110]; decide⟩
      rw [isFerrersPoint_iff] at hfer
      by_contra hne
      have hval : botHeightVec ![1, 1, 0] ⟨1, by rw [eastCount_110]; decide⟩ = 0 := by
        change botHeightVec ![1, 1, 0] ⟨1, _⟩ ≠ 1 at hne; omega
      have hps : TauCeti.prefixSum 1 ![1, 1, 0] = 1 := prefixSum_110_fin 0
      rcases hfer with ⟨_, hfer⟩
      dsimp only at hfer; rw [hval, zero_add, hps] at hfer; omega
  have htop_hv : ∀ i : Fin (NuPath.eastCount ![1, 1, 0]),
      (⊤ : NuTreeTamari ![1, 1, 0]).tree.heightVec i = 2 := fun i ↦ by
    rw [NuTreeTamari.tree_top, NuTree.heightVec_topTree]
  have hbot_c0 : (⊥ : NuTreeTamari ![1, 1, 0]).tree.heightVec c0 = 0 := by
    rw [hbot_hv c0]; rfl
  have hbot_c1 : (⊥ : NuTreeTamari ![1, 1, 0]).tree.heightVec c1 = 1 := by
    rw [hbot_hv c1]; rfl
  have hz_c0 : z.tree.heightVec c0 = 0 := by rw [hz_hv]; rfl
  have hz_c1 : z.tree.heightVec c1 = 2 := by rw [hz_hv]; rfl
  have htop_c0 : (⊤ : NuTreeTamari ![1, 1, 0]).tree.heightVec c0 = 2 := htop_hv c0
  have htop_c1 : (⊤ : NuTreeTamari ![1, 1, 0]).tree.heightVec c1 = 2 := htop_hv c1
  have hcov1 : (⊥ : NuTreeTamari ![1, 1, 0]) ⋖ z := by
    have hlt : (⊥ : NuTreeTamari ![1, 1, 0]) < z := lt_of_le_of_ne bot_le fun h ↦ by
      have hv := congrArg (fun v : NuTreeTamari ![1, 1, 0] ↦ v.tree.heightVec c1) h
      rw [hbot_c1, hz_c1] at hv; omega
    refine ⟨hlt, fun w hw1 hw2 ↦ ?_⟩
    have hw_hv1 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hw1.le)
    have hw_hv2 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hw2.le)
    have h1 := hw_hv1 c0; have h2 := hw_hv2 c0
    rw [hbot_c0] at h1; rw [hz_c0] at h2
    have h0 : w.tree.heightVec c0 = 0 := Nat.le_zero.mp h2
    have h1a := hw_hv1 c1; have h1b := hw_hv2 c1
    rw [hbot_c1] at h1a; rw [hz_c1] at h1b
    have hw1_cases : w.tree.heightVec c1 = 1 ∨ w.tree.heightVec c1 = 2 := by
      rcases eq_or_lt_of_le h1b with h | h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (Nat.lt_succ_iff.mp h) h1a)
    rcases hw1_cases with hw1' | hw2'
    · exact hw1.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec110_cases i with rfl | rfl
        · exact hbot_c0.trans h0.symm
        · exact hbot_c1.trans hw1'.symm)))
    · exact hw2.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec110_cases i with rfl | rfl
        · exact h0.trans hz_c0.symm
        · exact hw2'.trans hz_c1.symm)))
  have hcov2 : z ⋖ (⊤ : NuTreeTamari ![1, 1, 0]) := by
    have hlt : z < (⊤ : NuTreeTamari ![1, 1, 0]) := lt_of_le_of_ne le_top fun h ↦ by
      have hv := congrArg (fun v : NuTreeTamari ![1, 1, 0] ↦ v.tree.heightVec c0) h
      rw [hz_c0, htop_c0] at hv; omega
    refine ⟨hlt, fun w hw1 hw2 ↦ ?_⟩
    have hw_hv1 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hw1.le)
    have hw_hv2 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hw2.le)
    have ha := hw_hv1 c1; have hb := hw_hv2 c1
    rw [hz_c1] at ha; rw [htop_c1] at hb
    have h1 : w.tree.heightVec c1 = 2 := le_antisymm hb ha
    have h0a := hw_hv1 c0; rw [hz_c0] at h0a
    have h0b := hw_hv2 c0; rw [htop_c0] at h0b
    have hneq1 : w.tree.heightVec c0 ≠ 1 := fun heq ↦ by
      have hfer : IsFerrersPoint ![1, 1, 0] (c1.1 + 1, w.tree.heightVec c0) := by
        rw [isFerrersPoint_iff, heq]; have hps : TauCeti.prefixSum 2 ![1, 1, 0] = 2 :=
          prefixSum_110_fin 1
        rw [hps]; dsimp [c1]; decide
      have hle := w.tree.isTreeHeightVec.2 c0 c1 (by dsimp [c0, c1]; decide) hfer
      omega
    have hw0_cases : w.tree.heightVec c0 = 0 ∨ w.tree.heightVec c0 = 2 := by
      rcases eq_or_lt_of_le h0b with h | h
      · exact Or.inr h
      · rcases Nat.eq_zero_or_pos (w.tree.heightVec c0) with hz | hpos
        · exact Or.inl hz
        · exact False.elim (hneq1 (le_antisymm (Nat.lt_succ_iff.mp h) hpos))
    rcases hw0_cases with hw0 | hw2'
    · exact hw1.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec110_cases i with rfl | rfl
        · exact hz_c0.trans hw0.symm
        · exact hz_c1.trans h1.symm)))
    · exact hw2.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec110_cases i with rfl | rfl
        · exact hw2'.trans htop_c0.symm
        · exact h1.trans htop_c1.symm)))
  have hcard : (Finset.Icc (⊥ : NuTreeTamari ![1, 1, 0]) ⊤).card = 5 := by
    let p : Fin 5 → ℕ × ℕ := ![(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)]
    let mkTree : Fin 5 → NuTreeTamari ![1, 1, 0] := fun k ↦
      let f : Fin (NuPath.eastCount ![1, 1, 0]) → ℕ :=
        fun i ↦ if i.1 = 0 then (p k).1 else (p k).2
      have hf : IsTreeHeightVec ![1, 1, 0] f := by
        fin_cases k <;> exact isTreeHeightVec_110_check _ _ _ rfl rfl
          (by decide) (by decide) (by decide) (by decide)
      ⟨NuTree.ofHeightVec f hf⟩
    have hinj : Function.Injective mkTree := fun a b hab ↦ by
      have h0 := congrArg (fun v : NuTreeTamari ![1, 1, 0] ↦ v.tree.heightVec c0) hab
      have h1 := congrArg (fun v : NuTreeTamari ![1, 1, 0] ↦ v.tree.heightVec c1) hab
      dsimp [mkTree] at h0 h1
      rw [NuTree.heightVec_ofHeightVec, NuTree.heightVec_ofHeightVec] at h0 h1
      dsimp [c0, c1] at h0 h1
      fin_cases a <;> fin_cases b <;> simp_all [p]
    have hset : Finset.Icc (⊥ : NuTreeTamari ![1, 1, 0]) ⊤ = Finset.univ.image mkTree := by
      ext w; simp only [mem_Icc, mem_image, mem_univ, true_and]
      constructor
      · intro ⟨_, _⟩
        have hwa : w.tree.heightVec c0 ≤ 2 := w.tree.heightVec_le c0
        have hwb1 : 1 ≤ w.tree.heightVec c1 := by
          have hle := NuTree.heightVec_botTree_le w.tree c1
          rw [← NuTreeTamari.tree_bot, hbot_c1] at hle; exact hle
        have hwb2 : w.tree.heightVec c1 ≤ 2 := w.tree.heightVec_le c1
        have heq_w : ∀ a b : ℕ, w.tree.heightVec c0 = a → w.tree.heightVec c1 = b →
            ∀ k : Fin 5, p k = (a, b) → mkTree k = w := fun a b ha hb k hk ↦ by
          refine NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ ?_))
          dsimp [mkTree]; rw [NuTree.heightVec_ofHeightVec, hk]
          rcases fin_ec110_cases i with rfl | rfl <;> [exact ha.symm; exact hb.symm]
        have hw0_cases : w.tree.heightVec c0 = 0 ∨ w.tree.heightVec c0 = 1 ∨
            w.tree.heightVec c0 = 2 := by
          rcases eq_or_lt_of_le hwa with h | h
          · exact Or.inr (Or.inr h)
          · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with h1 | h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Nat.lt_one_iff.mp h1)
        have hw1_cases : w.tree.heightVec c1 = 1 ∨ w.tree.heightVec c1 = 2 := by
          rcases eq_or_lt_of_le hwb2 with h | h
          · exact Or.inr h
          · exact Or.inl (le_antisymm (Nat.lt_succ_iff.mp h) hwb1)
        rcases hw0_cases with ha | ha | ha
        · rcases hw1_cases with hb | hb
          · exact ⟨0, heq_w 0 1 ha hb 0 rfl⟩
          · exact ⟨1, heq_w 0 2 ha hb 1 rfl⟩
        · have hfer : IsFerrersPoint ![1, 1, 0] (c1.1 + 1, w.tree.heightVec c0) := by
            rw [isFerrersPoint_iff, ha]; have hps : TauCeti.prefixSum 2 ![1, 1, 0] = 2 :=
              prefixSum_110_fin 1
            rw [hps]; dsimp [c1]; decide
          have hc1_le := w.tree.isTreeHeightVec.2 c0 c1 (by dsimp [c0, c1]; decide) hfer
          have hb : w.tree.heightVec c1 = 1 := le_antisymm (by rwa [ha] at hc1_le) hwb1
          exact ⟨2, heq_w 1 1 ha hb 2 rfl⟩
        · rcases hw1_cases with hb | hb
          · exact ⟨3, heq_w 2 1 ha hb 3 rfl⟩
          · exact ⟨4, heq_w 2 2 ha hb 4 rfl⟩
      · rintro ⟨_, rfl⟩; exact ⟨bot_le, le_top⟩
    rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  exact ⟨z, hcov1, hcov2, hcard⟩

/-- Explicit height-$2$ square witness on `ν = ![1, 2, 0]`: two independent commuting rotations
yield a maximal chain `x ⋖ z ⋖ y` of length `2` with `(Finset.Icc x y).card = 4`. -/
theorem nuTreeTamari_square_witness :
    ∃ x z y : NuTreeTamari ![1, 2, 0],
      x ⋖ z ∧ z ⋖ y ∧ (Finset.Icc x y).card = 4 ∧ ¬ Order.IsLinearInterval x y 2 := by
  let hx_vec : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
    fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 2 else 1
  let hz_vec : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
    fun i ↦ if i.1 = 2 then 1 else 2
  let hy_vec : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ := fun _ ↦ 2
  have hhx : IsTreeHeightVec ![1, 2, 0] hx_vec :=
    isTreeHeightVec_120_check hx_vec 0 2 1 rfl rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hhz : IsTreeHeightVec ![1, 2, 0] hz_vec :=
    isTreeHeightVec_120_check hz_vec 2 2 1 rfl rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hhy : IsTreeHeightVec ![1, 2, 0] hy_vec :=
    isTreeHeightVec_120_check hy_vec 2 2 2 rfl rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨x, hxv⟩ := exists_nuTreeTamari_of_heightVec hx_vec hhx
  obtain ⟨z, hzv⟩ := exists_nuTreeTamari_of_heightVec hz_vec hhz
  obtain ⟨y, hyv⟩ := exists_nuTreeTamari_of_heightVec hy_vec hhy
  let c0 : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨0, by rw [eastCount_120]; decide⟩
  let c1 : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨1, by rw [eastCount_120]; decide⟩
  let c2 : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨2, by rw [eastCount_120]; decide⟩
  have hx0 : x.tree.heightVec c0 = 0 := by rw [hxv]; rfl
  have hx1 : x.tree.heightVec c1 = 2 := by rw [hxv]; rfl
  have hx2 : x.tree.heightVec c2 = 1 := by rw [hxv]; rfl
  have hz0 : z.tree.heightVec c0 = 2 := by rw [hzv]; rfl
  have hz1 : z.tree.heightVec c1 = 2 := by rw [hzv]; rfl
  have hz2 : z.tree.heightVec c2 = 1 := by rw [hzv]; rfl
  have hy0 : y.tree.heightVec c0 = 2 := by rw [hyv]
  have hy1 : y.tree.heightVec c1 = 2 := by rw [hyv]
  have hy2 : y.tree.heightVec c2 = 2 := by rw [hyv]
  have hcov1 : x ⋖ z := by
    have hlt : x < z := lt_of_le_of_ne
      (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · change x.tree.heightVec c0 ≤ z.tree.heightVec c0; rw [hx0, hz0]; decide
        · change x.tree.heightVec c1 ≤ z.tree.heightVec c1; rw [hx1, hz1]
        · change x.tree.heightVec c2 ≤ z.tree.heightVec c2; rw [hx2, hz2]))
      fun h ↦ by
        have hv := congrArg (fun v : NuTreeTamari ![1, 2, 0] ↦ v.tree.heightVec c0) h
        rw [hx0, hz0] at hv; omega
    refine ⟨hlt, fun u hu1 hu2 ↦ ?_⟩
    have h1 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hu1.le)
    have h2 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hu2.le)
    have ha1 := h1 c1; have hb1 := h2 c1; rw [hx1] at ha1; rw [hz1] at hb1
    have u1 : u.tree.heightVec c1 = 2 := le_antisymm hb1 ha1
    have ha2 := h1 c2; have hb2 := h2 c2; rw [hx2] at ha2; rw [hz2] at hb2
    have u2 : u.tree.heightVec c2 = 1 := le_antisymm hb2 ha2
    have u0a := h1 c0; have u0b := h2 c0; rw [hx0] at u0a; rw [hz0] at u0b
    have hneq1 : u.tree.heightVec c0 ≠ 1 := fun heq ↦ by
      have hfer : IsFerrersPoint ![1, 2, 0] (c1.1 + 1, u.tree.heightVec c0) := by
        rw [isFerrersPoint_iff, heq]
        have hps : TauCeti.prefixSum 2 ![1, 2, 0] = 3 := by rw [TauCeti.prefixSum_def]; decide
        rw [hps]; dsimp [c1]; decide
      have hle := u.tree.isTreeHeightVec.2 c0 c1 (by dsimp [c0, c1]; decide) hfer
      omega
    have hu0_cases : u.tree.heightVec c0 = 0 ∨ u.tree.heightVec c0 = 2 := by
      rcases eq_or_lt_of_le u0b with h | h
      · exact Or.inr h
      · rcases Nat.eq_zero_or_pos (u.tree.heightVec c0) with hz | hpos
        · exact Or.inl hz
        · exact False.elim (hneq1 (le_antisymm (Nat.lt_succ_iff.mp h) hpos))
    rcases hu0_cases with hu0 | hu0
    · exact hu1.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · exact hx0.trans hu0.symm
        · exact hx1.trans u1.symm
        · exact hx2.trans u2.symm)))
    · exact hu2.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · exact hu0.trans hz0.symm
        · exact u1.trans hz1.symm
        · exact u2.trans hz2.symm)))
  have hcov2 : z ⋖ y := by
    have hlt : z < y := lt_of_le_of_ne
      (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · change z.tree.heightVec c0 ≤ y.tree.heightVec c0; rw [hz0, hy0]
        · change z.tree.heightVec c1 ≤ y.tree.heightVec c1; rw [hz1, hy1]
        · change z.tree.heightVec c2 ≤ y.tree.heightVec c2; rw [hz2, hy2]; decide))
      fun h ↦ by
        have hv := congrArg (fun v : NuTreeTamari ![1, 2, 0] ↦ v.tree.heightVec c2) h
        rw [hz2, hy2] at hv; omega
    refine ⟨hlt, fun u hu1 hu2 ↦ ?_⟩
    have h1 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hu1.le)
    have h2 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hu2.le)
    have ha0 := h1 c0; have hb0 := h2 c0; rw [hz0] at ha0; rw [hy0] at hb0
    have u0 : u.tree.heightVec c0 = 2 := le_antisymm hb0 ha0
    have ha1 := h1 c1; have hb1 := h2 c1; rw [hz1] at ha1; rw [hy1] at hb1
    have u1 : u.tree.heightVec c1 = 2 := le_antisymm hb1 ha1
    have u2a := h1 c2; have u2b := h2 c2; rw [hz2] at u2a; rw [hy2] at u2b
    have hu2_cases : u.tree.heightVec c2 = 1 ∨ u.tree.heightVec c2 = 2 := by
      rcases eq_or_lt_of_le u2b with h | h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (Nat.lt_succ_iff.mp h) u2a)
    rcases hu2_cases with hu2' | hu2'
    · exact hu1.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · exact hz0.trans u0.symm
        · exact hz1.trans u1.symm
        · exact hz2.trans hu2'.symm)))
    · exact hu2.ne (NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ by
        rcases fin_ec120_cases i with rfl | rfl | rfl
        · exact u0.trans hy0.symm
        · exact u1.trans hy1.symm
        · exact hu2'.trans hy2.symm)))
  have hcard : (Finset.Icc x y).card = 4 := by
    let p : Fin 4 → ℕ × ℕ := ![(0, 1), (2, 1), (0, 2), (2, 2)]
    let mkTree : Fin 4 → NuTreeTamari ![1, 2, 0] := fun k ↦
      let f : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
        fun i ↦ if i.1 = 0 then (p k).1 else if i.1 = 1 then 2 else (p k).2
      have hf : IsTreeHeightVec ![1, 2, 0] f := by
        fin_cases k <;> exact isTreeHeightVec_120_check _ _ _ _ rfl rfl rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨NuTree.ofHeightVec f hf⟩
    have hinj : Function.Injective mkTree := fun a b hab ↦ by
      have h0 := congrArg (fun v : NuTreeTamari ![1, 2, 0] ↦ v.tree.heightVec c0) hab
      have h2 := congrArg (fun v : NuTreeTamari ![1, 2, 0] ↦ v.tree.heightVec c2) hab
      dsimp [mkTree] at h0 h2
      rw [NuTree.heightVec_ofHeightVec, NuTree.heightVec_ofHeightVec] at h0 h2
      dsimp [c0, c2] at h0 h2
      fin_cases a <;> fin_cases b <;> simp_all [p]
    have hset : Finset.Icc x y = Finset.univ.image mkTree := by
      ext u; simp only [mem_Icc, mem_image, mem_univ, true_and]
      constructor
      · intro ⟨hxu, huy⟩
        have h1 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hxu)
        have h2 := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp huy)
        have ha1 := h1 c1; have hb1 := h2 c1; rw [hx1] at ha1; rw [hy1] at hb1
        have u1 : u.tree.heightVec c1 = 2 := le_antisymm hb1 ha1
        have u0a := h1 c0; have u0b := h2 c0; rw [hx0] at u0a; rw [hy0] at u0b
        have u2a := h1 c2; have u2b := h2 c2; rw [hx2] at u2a; rw [hy2] at u2b
        have hneq1 : u.tree.heightVec c0 ≠ 1 := fun heq ↦ by
          have hfer : IsFerrersPoint ![1, 2, 0] (c1.1 + 1, u.tree.heightVec c0) := by
            rw [isFerrersPoint_iff, heq]
            have hps : TauCeti.prefixSum 2 ![1, 2, 0] = 3 := by rw [TauCeti.prefixSum_def]; decide
            rw [hps]; dsimp [c1]; decide
          have hle := u.tree.isTreeHeightVec.2 c0 c1 (by dsimp [c0, c1]; decide) hfer
          omega
        have heq_u : ∀ a b : ℕ, u.tree.heightVec c0 = a → u.tree.heightVec c2 = b →
            ∀ k : Fin 4, p k = (a, b) → mkTree k = u := fun a b ha hb k hk ↦ by
          refine NuTreeTamari.ext (NuTree.heightVec_injective (funext fun i ↦ ?_))
          dsimp [mkTree]; rw [NuTree.heightVec_ofHeightVec, hk]
          rcases fin_ec120_cases i with rfl | rfl | rfl <;>
            [exact ha.symm; exact u1.symm; exact hb.symm]
        have hu0_cases : u.tree.heightVec c0 = 0 ∨ u.tree.heightVec c0 = 2 := by
          rcases eq_or_lt_of_le u0b with h | h
          · exact Or.inr h
          · rcases Nat.eq_zero_or_pos (u.tree.heightVec c0) with hz | hpos
            · exact Or.inl hz
            · exact False.elim (hneq1 (le_antisymm (Nat.lt_succ_iff.mp h) hpos))
        have hu2_cases : u.tree.heightVec c2 = 1 ∨ u.tree.heightVec c2 = 2 := by
          rcases eq_or_lt_of_le u2b with h | h
          · exact Or.inr h
          · exact Or.inl (le_antisymm (Nat.lt_succ_iff.mp h) u2a)
        rcases hu0_cases with ha | ha <;> rcases hu2_cases with hb | hb
        · exact ⟨0, heq_u 0 1 ha hb 0 rfl⟩
        · exact ⟨2, heq_u 0 2 ha hb 2 rfl⟩
        · exact ⟨1, heq_u 2 1 ha hb 1 rfl⟩
        · exact ⟨3, heq_u 2 2 ha hb 3 rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun i ↦ ?_),
          NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun i ↦ ?_)⟩
        · dsimp [mkTree]; rw [NuTree.heightVec_ofHeightVec, hxv]
          rcases fin_ec120_cases i with rfl | rfl | rfl <;> fin_cases k <;> decide
        · dsimp [mkTree]; rw [NuTree.heightVec_ofHeightVec, hyv]
          rcases fin_ec120_cases i with rfl | rfl | rfl <;> fin_cases k <;> decide
    rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hnot : ¬ Order.IsLinearInterval x y 2 := fun hlin ↦ by
    have hcard_eq : (Finset.Icc x y).card = 3 :=
      (Order.isLinearInterval_iff_finset x y 2).mp hlin |>.2.2
    omega
  exact ⟨x, z, y, hcov1, hcov2, hcard, hnot⟩

/-- Complete classification of nontrivial linear intervals (`1 ≤ ℓ`) in `NuTreeTamari ν`: `[x, y]`
is a linear interval of length `ℓ` iff it is a left interval or a right interval of length `ℓ`. -/
theorem nuTreeTamari_isLinearInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Order.IsLinearInterval x y ℓ ↔
      IsNuTreeLeftInterval x y ℓ ∨ IsNuTreeRightInterval x y ℓ := by
  refine ⟨fun hlin ↦ ?_, fun h ↦ h.elim (·.isLinearInterval) (·.isLinearInterval)⟩
  revert y
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro y hlin
    exact Or.inl (covBy_iff_isNuTreeLeftInterval_one.mp
      (Order.isLinearInterval_one_iff.mp hlin))
  | succ k hk ih =>
    intro y hlin
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact (nuTreeTamari_isLinearInterval_two_iff x y).mp hlin
    · obtain ⟨b', hlin', hcov1, hmax⟩ := Order.isLinearInterval_succ_iff.mp hlin
      obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le hk2
      have hlin'_pred : Order.IsLinearInterval x b' (1 + k0 + 1) := by
        convert hlin' using 1; omega
      obtain ⟨b'', hlin'', hcov0, hmax'⟩ := Order.isLinearInterval_succ_iff.mp hlin'_pred
      have huniq2 : ∀ z, b'' < z → z < y → z = b' := fun z hz1 hz2 ↦
        le_antisymm (hmax z (hlin''.le.trans hz1.le) hz2) (by
          by_contra hnot
          rcases hlin.isChain.total ⟨hlin''.le.trans hz1.le, hz2.le⟩ ⟨hlin'.le, hcov1.le⟩
            with h | h
          · exact hcov0.2 hz1 (lt_of_le_of_ne h fun e ↦ hnot (e ▸ le_rfl))
          · exact hnot h)
      have hlin2 : Order.IsLinearInterval b'' y 2 :=
        Order.isLinearInterval_two_iff.mpr ⟨b', hcov0, hcov1, huniq2⟩
      have h2 := (nuTreeTamari_isLinearInterval_two_iff b'' y).mp hlin2
      rcases ih hlin' with hL_xb' | hR_xb'
      · obtain ⟨L, hb'_eq⟩ := (isNuTreeLeftInterval_iff_horizontalL x b' k).mp hL_xb'
        let b''_s : NuTreeTamari ν := ⟨addNuTreeHorizontalLStage x.tree L (k - 1) (by omega)⟩
        have hx_le_s : x ≤ b''_s := by
          have hchain : ∀ (m : ℕ) (hm : m ≤ k),
              x ≤ (⟨addNuTreeHorizontalLStage x.tree L m hm⟩ : NuTreeTamari ν) := by
            intro m hm; induction m with
            | zero => simp
            | succ m ihm =>
              exact (ihm (by omega)).trans (NuTreeTamari.le_iff.mpr
                (Relation.ReflTransGen.single
                  (rotationStepAt_addNuTreeHorizontalLStage x.tree L (m := m)
                    (by omega)).rotationStep))
          exact hchain (k - 1) (by omega)
        have hb'_tree_stage :
            b'.tree = addNuTreeHorizontalLStage x.tree L ((k - 1) + 1) (by omega) := by
          refine hb'_eq.trans ?_; change addNuTreeHorizontalLStage x.tree L k le_rfl = _
          congr 1; omega
        have hb'_eq_stage :
            b' = ⟨addNuTreeHorizontalLStage x.tree L ((k - 1) + 1) (by omega)⟩ :=
          NuTreeTamari.ext hb'_tree_stage
        have hs_cov_b' : b''_s ⋖ b' := by
          rw [NuTreeTamari.covBy_iff, hb'_eq_stage]
          exact (rotationStepAt_addNuTreeHorizontalLStage x.tree L (m := k - 1)
            (by omega)).rotationStep
        have hb''_eq_s : b'' = b''_s := by
          have hle := hmax' b''_s hx_le_s hs_cov_b'.lt
          exact (le_antisymm hle (by
            by_contra hnot
            exact hs_cov_b'.2 (lt_of_le_of_ne hle fun e ↦ hnot (e ▸ le_rfl)) hcov0.lt)).symm
        have hb''_tree : b''.tree = addNuTreeHorizontalLStage x.tree L (k - 1) (by omega) :=
          congrArg NuTreeTamari.tree hb''_eq_s
        have hstep_last : NuTreeRotationStepAt b''.tree b'.tree (L.q ⟨k - 1, by omega⟩) := by
          have hs := rotationStepAt_addNuTreeHorizontalLStage x.tree L (m := k - 1) (by omega)
          rwa [← hb''_tree, ← hb'_tree_stage] at hs
        have h2l : (2 : Fin 3) = Fin.last 2 := rfl
        rcases h2 with hL2 | hR2
        · rcases hL2 with ⟨_, ql, Tseq_l, hql_mem, hql_snd, hql_mono, hql_consec,
            hTl0, hTl2, hsteps_l⟩
          rw [← h2l] at hTl2
          let w_l : NuTreeTamari ν := ⟨Tseq_l 1⟩
          have hw_eq : Tseq_l 1 = b'.tree := by
            have hc1 : b'' ⋖ w_l := NuTreeTamari.covBy_iff.mpr (by
              have h0 := (hsteps_l 0).rotationStep; simpa [hTl0] using h0)
            have hc2 : w_l ⋖ y := NuTreeTamari.covBy_iff.mpr (by
              have h1 := (hsteps_l 1).rotationStep; simpa [hTl2] using h1)
            exact congrArg NuTreeTamari.tree (huniq2 w_l hc1.lt hc2.lt)
          have hql0_step : NuTreeRotationStepAt b''.tree b'.tree (ql 0) := by
            have h0 := hsteps_l 0; simpa [hTl0, hw_eq] using h0
          have hql0_eq : ql 0 = L.q ⟨k - 1, by omega⟩ :=
            nuTreeRotationStepAt_unique_node hql0_step hstep_last
          obtain ⟨_, _, hrm_b'', _, _, _, hrect_m⟩ :=
            step_rect_horizontalL x.tree L (m := k - 1) (by omega)
          have hrm_in : L.q (Fin.last k) ∈ b''.tree.nodes := by
            rw [hb''_tree]; change L.q (Fin.last k) ∈ addNuTreeHorizontalLNodes x.tree L (k - 1)
            convert hrm_b'' using 2; exact Fin.ext (by dsimp; omega)
          have hql1_le_rm : (ql 1).1 ≤ (L.q (Fin.last k)).1 := by
            by_cases hle2 : (L.q (Fin.last k)).1 ≤ (ql 2).1
            · have hrm_y : (L.q (Fin.last k)).2 = (ql 0).2 := by
                rw [hql0_eq, L.q_snd (Fin.last k), L.q_snd ⟨k - 1, by omega⟩]
              have hin := hql_consec (L.q (Fin.last k)) hrm_in hrm_y
                (by rw [hql0_eq]; exact L.strictMono_fst.monotone (Fin.le_last _)) hle2
              rcases mem_image.mp hin with ⟨j, _, hj⟩
              fin_cases j
              · change ql 0 = L.q (Fin.last k) at hj
                rw [hql0_eq] at hj
                have := congrArg Fin.val (L.strictMono_fst.injective (congrArg Prod.fst hj))
                dsimp at this; omega
              · change ql 1 = L.q (Fin.last k) at hj; exact (congrArg Prod.fst hj).le
              · change ql 2 = L.q (Fin.last k) at hj
                exact (hql_mono (show (1 : Fin 3) < 2 by decide)).le.trans
                  (congrArg Prod.fst hj).le
            · exact (hql_mono (show (1 : Fin 3) < 2 by decide)).le.trans (not_le.mp hle2).le
          have hql1_eq : ql 1 = L.q (Fin.last k) := by
            have hql1_lt : (L.q ⟨k - 1, by omega⟩).1 < (ql 1).1 :=
              hql0_eq ▸ hql_mono (show (0 : Fin 3) < 1 by decide)
            have hql1_y : (ql 1).2 = (L.q 0).2 :=
              (hql_snd 1).trans (hql0_eq ▸ L.q_snd _)
            have hlast_eq : L.q ⟨(k - 1) + 1, by omega⟩ = L.q (Fin.last k) :=
              congrArg L.q (Fin.ext (by dsimp; omega))
            have hmem_m : ql 1 ∈ addNuTreeHorizontalLNodes x.tree L (k - 1) ∩
                rectFinset ((L.q ⟨k - 1, by omega⟩).1, L.p.2)
                  (L.q ⟨(k - 1) + 1, by omega⟩) := by
              refine mem_inter.mpr ⟨by have h := hql_mem 1; rwa [hb''_tree] at h,
                mem_rectFinset.mpr ?_⟩
              rw [hlast_eq]
              exact ⟨by omega, by omega, by rw [L.q_snd]; omega,
                by rw [L.q_snd]; have := L.lt_p_snd; omega⟩
            rcases mem_insert.mp (hrect_m hmem_m) with h | h
            · have := congrArg Prod.snd h; have := L.lt_p_snd; omega
            · rcases mem_insert.mp h with h | h
              · have := congrArg Prod.fst h; omega
              · rw [mem_singleton, hlast_eq] at h; exact h
          have hql2_y : (ql 2).2 = (L.q 0).2 := (hql_snd 2).trans (hql0_eq ▸ L.q_snd _)
          have hql2_x : ql 2 ∈ x.tree.nodes := by
            have h := hql_mem 2; rw [hb''_tree] at h
            change ql 2 ∈ addNuTreeHorizontalLNodes x.tree L (k - 1) at h
            rw [addNuTreeHorizontalLNodes_def] at h
            simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and] at h
            rcases h with ⟨huX, _⟩ | ⟨j, _, hj⟩
            · exact huX
            · have := congrArg Prod.snd hj; have := L.lt_p_snd; omega
          let q_ext : Fin (k + 2) → ℕ × ℕ := Fin.snoc L.q (ql 2)
          let Tseq_ext : Fin (k + 2) → NuTree ν :=
            Fin.snoc (fun i : Fin (k + 1) ↦
              addNuTreeHorizontalLStage x.tree L i.1 (Nat.le_of_lt_succ i.isLt)) y.tree
          have hgoal : IsNuTreeLeftInterval x y (k + 1) := by
            refine ⟨by omega, q_ext, Tseq_ext, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
              fun u huX huy hux1 hux2 ↦ ?_, by simp [Tseq_ext], by simp [Tseq_ext], fun m ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [q_ext, hql2_x]
              · simp only [q_ext, Fin.snoc_castSucc]; exact L.q_mem j
            · have hq0 : q_ext 0 = L.q 0 := by simp [q_ext]
              rw [hq0]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [q_ext, hql2_y]
              · simp only [q_ext, Fin.snoc_castSucc]; exact L.q_snd j
            · revert hij; refine Fin.lastCases (fun hij_last ↦ ?_) (fun j₀ hij_cs ↦ ?_) j
              · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hij_last.ne
                simp only [q_ext, Fin.snoc_castSucc, Fin.snoc_last]
                exact (L.strictMono_fst.monotone (Fin.le_last i₀)).trans_lt
                  (hql1_eq ▸ hql_mono (show (1 : Fin 3) < 2 by decide))
              · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last
                  (hij_cs.trans_le (Fin.le_last _)).ne
                simp only [q_ext, Fin.snoc_castSucc]
                exact L.strictMono_fst (Fin.castSucc_lt_castSucc_iff.mp hij_cs)
            · have hq0 : q_ext 0 = L.q 0 := by simp [q_ext]
              have hqlast : q_ext (Fin.last (k + 1)) = ql 2 := by simp [q_ext]
              rw [hq0] at huy hux1; rw [hqlast] at hux2
              by_cases hle_lk : u.1 ≤ (L.q (Fin.last k)).1
              · have hmem_rect : u ∈ x.tree.nodes ∩ rectFinset L.p (L.q (Fin.last k)) := by
                  refine mem_inter.mpr ⟨huX, mem_rectFinset.mpr ?_⟩
                  have hx_a : L.p.1 ≤ (L.q (Fin.last k)).1 :=
                    L.p_fst.trans_le (L.strictMono_fst.monotone (Fin.zero_le _))
                  have hy_a : (L.q (Fin.last k)).2 ≤ L.p.2 := (L.q_snd _).trans_le L.lt_p_snd.le
                  rw [min_eq_left hx_a, max_eq_right hx_a, min_eq_right hy_a, max_eq_left hy_a]
                  exact ⟨L.p_fst ▸ hux1, hle_lk, (L.q_snd _).trans_le huy.symm.le,
                    huy.trans_le L.lt_p_snd.le⟩
                rw [L.inter_rect_eq, mem_insert, mem_image] at hmem_rect
                rcases hmem_rect with rfl | ⟨j, _, rfl⟩
                · exact (L.lt_p_snd.ne huy.symm).elim
                · exact mem_image.mpr ⟨j.castSucc, mem_univ _, by simp [q_ext]⟩
              · have hu_b'' : u ∈ b''.tree.nodes := by
                  rw [hb''_tree]; change u ∈ addNuTreeHorizontalLNodes x.tree L (k - 1)
                  refine mem_union_left _ (mem_sdiff.mpr ⟨huX, ?_⟩)
                  simp only [mem_image, mem_filter, mem_univ, true_and]; rintro ⟨j, hj, rfl⟩
                  have := L.strictMono_fst.monotone (Fin.le_last j); omega
                have hge_ql0 : (ql 0).1 ≤ u.1 := by
                  rw [hql0_eq]
                  exact (L.strictMono_fst.monotone (Fin.le_last ⟨k - 1, by omega⟩)).trans
                    (not_le.mp hle_lk).le
                have hin := hql_consec u hu_b'' (by rw [hql0_eq, L.q_snd]; exact huy)
                  hge_ql0 hux2
                rcases mem_image.mp hin with ⟨j, _, rfl⟩
                fin_cases j
                · change ¬ (ql 0).1 ≤ (L.q (Fin.last k)).1 at hle_lk
                  have := L.strictMono_fst.monotone (Fin.le_last (⟨k - 1, by omega⟩ : Fin (k + 1)))
                  rw [hql0_eq] at hle_lk; omega
                · change ¬ (ql 1).1 ≤ (L.q (Fin.last k)).1 at hle_lk
                  rw [hql1_eq] at hle_lk; omega
                · exact mem_image.mpr ⟨Fin.last (k + 1), mem_univ _, by simp [q_ext]⟩
            · refine Fin.lastCases ?_ (fun j ↦ ?_) m
              · have h1 := hsteps_l 1
                change NuTreeRotationStepAt (Tseq_ext (Fin.last k).castSucc)
                  (Tseq_ext (Fin.last k).succ) (q_ext (Fin.last k).castSucc)
                have hts1 : Tseq_ext (Fin.last k).castSucc = b'.tree := by
                  dsimp only [Tseq_ext]; rw [Fin.snoc_castSucc]; exact hb'_eq.symm
                have hts2 : Tseq_ext (Fin.last k).succ = y.tree := by
                  rw [Fin.succ_last]; simp [Tseq_ext]
                have hq_last : q_ext (Fin.last k).castSucc = ql 1 := by
                  dsimp only [q_ext]; rw [Fin.snoc_castSucc]; exact hql1_eq.symm
                rw [hts1, hts2, hq_last]
                change NuTreeRotationStepAt (Tseq_l 1) (Tseq_l 2) (ql 1) at h1
                simpa [hw_eq, hTl2] using h1
              · have h1 : Tseq_ext j.castSucc.castSucc =
                    addNuTreeHorizontalLStage x.tree L j.1 j.isLt.le := by
                  dsimp only [Tseq_ext]; rw [Fin.snoc_castSucc]; rfl
                have h2 : Tseq_ext j.castSucc.succ =
                    addNuTreeHorizontalLStage x.tree L (j.1 + 1) (Nat.succ_le_of_lt j.isLt) := by
                  have hcs2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
                  dsimp only [Tseq_ext]; rw [hcs2, Fin.snoc_castSucc]; rfl
                have h3 : q_ext j.castSucc.castSucc = L.q j.castSucc := by
                  dsimp only [q_ext]; rw [Fin.snoc_castSucc]
                change NuTreeRotationStepAt (Tseq_ext j.castSucc.castSucc)
                  (Tseq_ext j.castSucc.succ) (q_ext j.castSucc.castSucc)
                rw [h1, h2, h3]
                exact rotationStepAt_addNuTreeHorizontalLStage x.tree L j.isLt
          exact Or.inl hgoal
        · exfalso
          rcases hR2 with ⟨_, qr, Tseq_r, hqr_mem, hqr_fst, hqr_mono, hqr_consec,
            hTr0, hTr2, hsteps_r⟩
          rw [← h2l] at hTr2
          let w_r : NuTreeTamari ν := ⟨Tseq_r 1⟩
          have hw_eq : Tseq_r 1 = b'.tree := by
            have hc1 : b'' ⋖ w_r := NuTreeTamari.covBy_iff.mpr (by
              have h0 := (hsteps_r 0).rotationStep; simpa [hTr0] using h0)
            have hc2 : w_r ⋖ y := NuTreeTamari.covBy_iff.mpr (by
              have h1 := (hsteps_r 1).rotationStep; simpa [hTr2] using h1)
            exact congrArg NuTreeTamari.tree (huniq2 w_r hc1.lt hc2.lt)
          have hqr0_step : NuTreeRotationStepAt b''.tree b'.tree (qr 0) := by
            have h0 := hsteps_r 0; simpa [hTr0, hw_eq] using h0
          have hqr0_eq : qr 0 = L.q ⟨k - 1, by omega⟩ :=
            nuTreeRotationStepAt_unique_node hqr0_step hstep_last
          obtain ⟨hpm_b'', _, _, hpy_m, _, hlt_xm, hrect_m⟩ :=
            step_rect_horizontalL x.tree L (m := k - 1) (by omega)
          have hpm_in : ((L.q ⟨k - 1, by omega⟩).1, L.p.2) ∈ b''.tree.nodes := by
            rw [hb''_tree]; exact hpm_b''
          have hqr1_le : (qr 1).2 ≤ L.p.2 := by
            by_cases hle2 : L.p.2 ≤ (qr 2).2
            · have hin := hqr_consec ((L.q ⟨k - 1, by omega⟩).1, L.p.2) hpm_in
                (by rw [hqr0_eq]) (by rw [hqr0_eq]; exact hpy_m.le) hle2
              rcases mem_image.mp hin with ⟨j, _, hj⟩
              fin_cases j
              · change qr 0 = ((L.q ⟨k - 1, by omega⟩).1, L.p.2) at hj
                have := congrArg Prod.snd hj; rw [hqr0_eq] at this; dsimp at hpy_m; omega
              · change qr 1 = ((L.q ⟨k - 1, by omega⟩).1, L.p.2) at hj
                exact (congrArg Prod.snd hj).le
              · change qr 2 = ((L.q ⟨k - 1, by omega⟩).1, L.p.2) at hj
                exact (hqr_mono (show (1 : Fin 3) < 2 by decide)).le.trans
                  (congrArg Prod.snd hj).le
            · exact (hqr_mono (show (1 : Fin 3) < 2 by decide)).le.trans (not_le.mp hle2).le
          have hqr1_eq : qr 1 = ((L.q ⟨k - 1, by omega⟩).1, L.p.2) := by
            have hqr1_gt : (L.q ⟨k - 1, by omega⟩).2 < (qr 1).2 :=
              hqr0_eq ▸ hqr_mono (show (0 : Fin 3) < 1 by decide)
            have hqr1_x : (qr 1).1 = (L.q ⟨k - 1, by omega⟩).1 :=
              (hqr_fst 1).trans (congrArg Prod.fst hqr0_eq)
            have hmem_m : qr 1 ∈ addNuTreeHorizontalLNodes x.tree L (k - 1) ∩
                rectFinset ((L.q ⟨k - 1, by omega⟩).1, L.p.2)
                  (L.q ⟨(k - 1) + 1, by omega⟩) := by
              refine mem_inter.mpr ⟨by have h := hqr_mem 1; rwa [hb''_tree] at h,
                mem_rectFinset.mpr ?_⟩
              have hx_a : (L.q ⟨k - 1, by omega⟩).1 ≤ (L.q ⟨(k - 1) + 1, by omega⟩).1 := hlt_xm.le
              have hy_a : (L.q ⟨(k - 1) + 1, by omega⟩).2 ≤ L.p.2 := by
                rw [L.q_snd]; exact L.lt_p_snd.le
              rw [min_eq_left hx_a, max_eq_right hx_a, min_eq_right hy_a, max_eq_left hy_a]
              exact ⟨hqr1_x.ge, hqr1_x ▸ hlt_xm.le,
                ((L.q_snd _).trans (L.q_snd _).symm).trans_le hqr1_gt.le, hqr1_le⟩
            rcases mem_insert.mp (hrect_m hmem_m) with h | h
            · exact h
            · rcases mem_insert.mp h with h | h
              · have := congrArg Prod.snd h; rw [L.q_snd, L.q_snd] at hqr1_gt this; omega
              · rw [mem_singleton] at h; have := congrArg Prod.fst h; omega
          have hqr1_step : NuTreeRotationStepAt b'.tree y.tree (qr 1) := by
            have h1 := hsteps_r 1
            change NuTreeRotationStepAt (Tseq_r 1) (Tseq_r 2) (qr 1) at h1
            simpa [hw_eq, hTr2] using h1
          obtain ⟨⟨_, hp_lt_n, hqr1_left, _⟩, _⟩ := hqr1_step.heightVec_spec
          have hp_in_b' : L.p ∈ b'.tree.nodes := by
            rw [hb'_eq]; change L.p ∈ addNuTreeHorizontalLNodes x.tree L k
            refine mem_union_left _ (mem_sdiff.mpr ⟨L.p_mem, ?_⟩)
            simp only [mem_image, mem_filter, mem_univ, true_and]; rintro ⟨j, _, hj⟩
            have := congrArg Prod.snd hj; rw [L.q_snd] at this; exact L.lt_p_snd.ne this
          have hqr1_snd_eq : (qr 1).2 = L.p.2 := by rw [hqr1_eq]
          have hle_left := b'.tree.leftmostCol_le ⟨(qr 1).2, Nat.lt_succ_of_lt hp_lt_n⟩
            hp_in_b' hqr1_snd_eq.symm
          rw [← hqr1_left, hqr1_eq, L.p_fst] at hle_left
          have hlt_0d : (L.q 0).1 < (L.q ⟨k - 1, by omega⟩).1 :=
            L.strictMono_fst (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp; omega)))
          omega
      · obtain ⟨L, hx_eq⟩ := (isNuTreeRightInterval_iff_verticalL x b' k).mp hR_xb'
        let b''_s : NuTreeTamari ν := ⟨subNuTreeVerticalLStage b'.tree L 1 (by omega)⟩
        have hx_le_s : x ≤ b''_s := by
          have hchain : ∀ (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k),
              (⟨subNuTreeVerticalLStage b'.tree L m hmk⟩ : NuTreeTamari ν) ≤ b''_s := by
            intro m hm hmk
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
            induction t with
            | zero => rfl
            | succ t iht =>
              have hstep := (rotationStepAt_subNuTreeVerticalLStage b'.tree L
                (m := 1 + t) (by omega)).rotationStep
              exact (NuTreeTamari.le_iff.mpr (Relation.ReflTransGen.single hstep)).trans
                (iht (by omega) (by omega))
          have h := hchain k (by omega) le_rfl
          rwa [show (⟨subNuTreeVerticalLStage b'.tree L k le_rfl⟩ : NuTreeTamari ν) = x from
            NuTreeTamari.ext hx_eq.symm] at h
        have hs_cov_b' : b''_s ⋖ b' := by
          rw [NuTreeTamari.covBy_iff]
          have hs :=
            (rotationStepAt_subNuTreeVerticalLStage b'.tree L (m := 0) (by omega)).rotationStep
          rwa [subNuTreeVerticalLStage_zero] at hs
        have hb''_eq_s : b'' = b''_s := by
          have hle := hmax' b''_s hx_le_s hs_cov_b'.lt
          exact (le_antisymm hle (by
            by_contra hnot
            exact hs_cov_b'.2 (lt_of_le_of_ne hle fun e ↦ hnot (e ▸ le_rfl)) hcov0.lt)).symm
        have hb''_tree : b''.tree = subNuTreeVerticalLStage b'.tree L 1 (by omega) :=
          congrArg NuTreeTamari.tree hb''_eq_s
        have hstep_last : NuTreeRotationStepAt b''.tree b'.tree
            (L.p.1, (L.q' ⟨1, by omega⟩).2) := by
          have hs := rotationStepAt_subNuTreeVerticalLStage b'.tree L (m := 0) (by omega)
          rwa [subNuTreeVerticalLStage_zero, ← hb''_tree] at hs
        rcases h2 with hL2 | hR2
        · exfalso
          obtain ⟨Lh, hy_eq⟩ := (isNuTreeLeftInterval_iff_horizontalL b'' y 2).mp hL2
          let w_l : NuTreeTamari ν := ⟨addNuTreeHorizontalLStage b''.tree Lh 1 (by omega)⟩
          have hw_eq : addNuTreeHorizontalLStage b''.tree Lh 1 (by omega) = b'.tree := by
            have hc1 : b'' ⋖ w_l := NuTreeTamari.covBy_iff.mpr (by
              have h0 := (rotationStepAt_addNuTreeHorizontalLStage b''.tree Lh (m := 0)
                (by omega)).rotationStep
              rwa [addNuTreeHorizontalLStage_zero] at h0)
            have hc2 : w_l ⋖ y := NuTreeTamari.covBy_iff.mpr (by
              have h1 := (rotationStepAt_addNuTreeHorizontalLStage b''.tree Lh (m := 1)
                (by omega)).rotationStep
              have hy_stage : y.tree = addNuTreeHorizontalLStage b''.tree Lh (1 + 1) le_rfl :=
                hy_eq
              rwa [← hy_stage] at h1)
            exact congrArg NuTreeTamari.tree (huniq2 w_l hc1.lt hc2.lt)
          let c₁ : Fin (NuPath.eastCount ν) := ⟨(L.q' 0).1 - 1, (verticalL_q'0_pos L).2⟩
          let ch0 : Fin (NuPath.eastCount ν) := ⟨(Lh.q 1).1 - 1, (horizontalL_q_pos Lh 0).2⟩
          let c₂ : Fin (NuPath.eastCount ν) := ⟨(Lh.q 2).1 - 1, (horizontalL_q_pos Lh 1).2⟩
          have hc₁_fst : c₁.1 + 1 = (L.q' 0).1 := by
            have := (verticalL_q'0_pos L).1; dsimp [c₁]; omega
          have hch0_fst : ch0.1 + 1 = (Lh.q 1).1 := by
            have hpos0 : 1 ≤ (Lh.q 1).1 := (horizontalL_q_pos Lh 0).1
            dsimp [ch0]; omega
          have hc₂_fst : c₂.1 + 1 = (Lh.q 2).1 := by
            have hpos1 : 1 ≤ (Lh.q 2).1 := (horizontalL_q_pos Lh 1).1
            dsimp [c₂]; omega
          obtain ⟨hhb''1, hhb''_out⟩ := heightVec_subNuTreeVerticalLStage b'.tree L 1 (by omega)
          rw [← hb''_tree] at hhb''1 hhb''_out
          obtain ⟨hhb'0, _⟩ := heightVec_subNuTreeVerticalLStage b'.tree L 0 (Nat.zero_le k)
          rw [subNuTreeVerticalLStage_zero] at hhb'0
          obtain ⟨hl1_1, hl1_2, hl1_3⟩ :=
            heightVec_addNuTreeHorizontalLStage b''.tree Lh 1 (by omega)
          rw [hw_eq] at hl1_1 hl1_2 hl1_3
          have hlt_L1 : (L.q' ⟨1, by omega⟩).2 < (L.q' 0).2 :=
            L.strictAnti_snd (Fin.lt_def.mpr (by dsimp; omega))
          have hch0_eq : ch0 = c₁ := by
            by_contra hne
            have h1 := hl1_1 0 Nat.zero_lt_one
            have hne1 : ch0.1 + 1 ≠ (L.q' 0).1 := fun e ↦ hne (Fin.ext (by omega))
            have h2 := hhb''_out ch0 hne1
            obtain ⟨_, hl0_2, _⟩ := heightVec_addNuTreeHorizontalLStage b''.tree Lh 0 (by omega)
            rw [addNuTreeHorizontalLStage_zero] at hl0_2
            have h3 := hl0_2 0 (Nat.zero_le _)
            change b'.tree.heightVec ch0 = Lh.p.2 at h1
            change b''.tree.heightVec ch0 = (Lh.q 0).2 at h3
            have := Lh.lt_p_snd; omega
          have hc₁_lt_c₂ : c₁ < c₂ := by
            rw [← hch0_eq]; refine Fin.lt_def.mpr ?_
            have hlt_q : (Lh.q 1).1 < (Lh.q 2).1 := Lh.strictMono_fst (by decide)
            omega
          obtain ⟨hhy1, hhy_out⟩ := heightVec_addNuTreeHorizontalL b''.tree Lh
          rw [← hy_eq] at hhy1 hhy_out
          obtain ⟨hhx1, hhx_out⟩ := heightVec_subNuTreeVerticalL b'.tree L
          rw [← hx_eq] at hhx1 hhx_out
          have hy_c₂ : y.tree.heightVec c₂ = Lh.p.2 := hhy1 1
          have hb'_c₂ : b'.tree.heightVec c₂ = (Lh.q 0).2 := hl1_2 1 le_rfl
          have hx_c₂ : x.tree.heightVec c₂ = (Lh.q 0).2 := by
            rw [hhx_out c₂ (fun e ↦ hc₁_lt_c₂.ne' (Fin.ext (by omega))), hb'_c₂]
          have hq0_eq_L1 : (Lh.q 0).2 = (L.q' ⟨1, by omega⟩).2 := by
            obtain ⟨_, hl0_2, _⟩ := heightVec_addNuTreeHorizontalLStage b''.tree Lh 0 (by omega)
            rw [addNuTreeHorizontalLStage_zero] at hl0_2
            have h3 : b''.tree.heightVec ch0 = (Lh.q 0).2 := hl0_2 0 (Nat.zero_le _)
            rw [hch0_eq, hhb''1] at h3; exact h3.symm
          have hp_eq_L0 : Lh.p.2 = (L.q' 0).2 := by
            have h1 : b'.tree.heightVec ch0 = Lh.p.2 := hl1_1 0 Nat.zero_lt_one
            rw [hch0_eq, hhb'0] at h1; exact h1.symm
          have hx_c₁_lt_c₂ : x.tree.heightVec c₁ < x.tree.heightVec c₂ := by
            rw [hhx1, hx_c₂, hq0_eq_L1]
            exact L.strictAnti_snd (Fin.lt_def.mpr (by dsimp; omega))
          have hnot_fer : ¬ IsFerrersPoint ν (c₂.1 + 1, x.tree.heightVec c₁) := fun hf ↦
            hx_c₁_lt_c₂.not_ge (x.tree.isTreeHeightVec.2 c₁ c₂ hc₁_lt_c₂ hf)
          have hle_xy : x.tree.heightVec ≤ y.tree.heightVec :=
            (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hlin.le)
          have hout_xy : ∀ u : Fin (NuPath.eastCount ν), u ≠ c₁ → u ≠ c₂ →
              y.tree.heightVec u = x.tree.heightVec u := fun u hu1 hu2 ↦ by
            have hnot_h : ∀ j : Fin 2, u.1 + 1 ≠ (Lh.q j.succ).1 := fun j heq ↦ by
              fin_cases j
              · exact hu1 (hch0_eq ▸ Fin.ext (by change u.1 + 1 = (Lh.q 1).1 at heq; omega))
              · exact hu2 (Fin.ext (by change u.1 + 1 = (Lh.q 2).1 at heq; omega))
            have hu_ne_L : u.1 + 1 ≠ (L.q' 0).1 := fun e ↦ hu1 (Fin.ext (by omega))
            rw [hhy_out u hnot_h, hhb''_out u hu_ne_L, hhx_out u hu_ne_L]
          have hh_by :
              IsTreeHeightVec ν (Function.update x.tree.heightVec c₂ (y.tree.heightVec c₂)) :=
            isTreeHeightVec_update_of_two hle_xy hout_xy fun _ hf ↦ (hnot_fer hf).elim
          let z_by : NuTreeTamari ν := ⟨NuTree.ofHeightVec _ hh_by⟩
          have hz_hv : z_by.tree.heightVec =
              Function.update x.tree.heightVec c₂ (y.tree.heightVec c₂) :=
            NuTree.heightVec_ofHeightVec _ hh_by
          have hxz : x ≤ z_by :=
            NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun v ↦ by
              rw [hz_hv]; by_cases h : v = c₂
              · subst h; rw [Function.update_self]; exact hle_xy c₂
              · rw [Function.update_of_ne h])
          have hzy : z_by < y := lt_of_le_of_ne
            (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr fun v ↦ by
              rw [hz_hv]; by_cases h2 : v = c₂
              · subst h2; rw [Function.update_self]
              · rw [Function.update_of_ne h2]; exact hle_xy v))
            fun heq ↦ by
              have hv := congrArg (fun v : NuTreeTamari ν ↦ v.tree.heightVec c₁) heq
              have hy_c₁ : y.tree.heightVec c₁ = Lh.p.2 := by rw [← hch0_eq]; exact hhy1 0
              rw [hz_hv, Function.update_of_ne hc₁_lt_c₂.ne, hhx1, hy_c₁, hp_eq_L0] at hv
              have hlt0k : (L.q' (Fin.last k)).2 < (L.q' 0).2 := L.strictAnti_snd
                (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp; omega)))
              exact hlt0k.ne hv
          have hzb' := (NuTree.tamariLE_iff_heightVec_le _ _).mp
            (NuTreeTamari.le_iff.mp (hmax z_by hxz hzy)) c₂
          rw [hz_hv, Function.update_self, hy_c₂, hb'_c₂] at hzb'
          exact Lh.lt_p_snd.not_ge hzb'
        · have h2l : (2 : Fin 3) = Fin.last 2 := rfl
          rcases hR2 with ⟨_, qr, Tseq_r, hqr_mem, hqr_fst, hqr_mono, hqr_consec,
            hTr0, hTr2, hsteps_r⟩
          rw [← h2l] at hTr2
          let w_r : NuTreeTamari ν := ⟨Tseq_r 1⟩
          have hw_eq : Tseq_r 1 = b'.tree := by
            have hc1 : b'' ⋖ w_r := NuTreeTamari.covBy_iff.mpr (by
              have h0 := (hsteps_r 0).rotationStep; simpa [hTr0] using h0)
            have hc2 : w_r ⋖ y := NuTreeTamari.covBy_iff.mpr (by
              have h1 := (hsteps_r 1).rotationStep; simpa [hTr2] using h1)
            exact congrArg NuTreeTamari.tree (huniq2 w_r hc1.lt hc2.lt)
          have hqr0_step : NuTreeRotationStepAt b''.tree b'.tree (qr 0) := by
            have h0 := hsteps_r 0; simpa [hTr0, hw_eq] using h0
          have hqr0_eq : qr 0 = (L.p.1, (L.q' ⟨1, by omega⟩).2) :=
            nuTreeRotationStepAt_unique_node hqr0_step hstep_last
          obtain ⟨hpm_u, _, _, hpy_u, _, hrect_u, _⟩ :=
            upward_nw_of_verticalL b'.tree L (m := 0) (by omega)
          have hp_eq_pm : (L.p.1, (L.q' ⟨0, by omega⟩).2) = L.p :=
            Prod.ext rfl L.q'_zero_snd
          have hp_in_b'' : L.p ∈ b''.tree.nodes := by
            rw [hb''_tree, ← hp_eq_pm]; exact hpm_u
          have hqr1_le : (qr 1).2 ≤ L.p.2 := by
            by_cases hle2 : L.p.2 ≤ (qr 2).2
            · have hin := hqr_consec L.p hp_in_b'' (by rw [hqr0_eq])
                (by rw [hqr0_eq, ← hp_eq_pm]; exact hpy_u.le) hle2
              rcases mem_image.mp hin with ⟨j, _, hj⟩
              fin_cases j
              · change qr 0 = L.p at hj
                have hpy_u' : (L.q' ⟨1, by omega⟩).2 < L.p.2 := by
                  have h := hp_eq_pm ▸ hpy_u; exact h
                have := congrArg Prod.snd hj; rw [hqr0_eq] at this; dsimp at this; omega
              · change qr 1 = L.p at hj; exact (congrArg Prod.snd hj).le
              · change qr 2 = L.p at hj
                exact (hqr_mono (show (1 : Fin 3) < 2 by decide)).le.trans
                  (congrArg Prod.snd hj).le
            · exact (hqr_mono (show (1 : Fin 3) < 2 by decide)).le.trans (not_le.mp hle2).le
          have hqr1_eq : qr 1 = L.p := by
            have hqr1_gt : (L.q' ⟨1, by omega⟩).2 < (qr 1).2 := by
              have h0 := congrArg Prod.snd hqr0_eq; dsimp at h0
              exact h0 ▸ hqr_mono (show (0 : Fin 3) < 1 by decide)
            have hqr1_x : (qr 1).1 = L.p.1 := by
              have h0 := congrArg Prod.fst hqr0_eq; dsimp at h0
              exact (hqr_fst 1).trans h0
            have hmem_u : qr 1 ∈ (subNuTreeVerticalLStage b'.tree L 1 (by omega)).nodes ∩
                rectFinset L.p (L.q' ⟨1, by omega⟩) := by
              refine mem_inter.mpr ⟨by have h := hqr_mem 1; rwa [hb''_tree] at h,
                mem_rectFinset.mpr ?_⟩
              have hx_a : L.p.1 ≤ (L.q' ⟨1, by omega⟩).1 := by
                rw [L.q'_fst]; exact L.p_fst_lt.le
              have hy_a : (L.q' ⟨1, by omega⟩).2 ≤ L.p.2 := by
                rw [← L.q'_zero_snd]; exact L.strictAnti_snd.antitone (Fin.zero_le _)
              rw [min_eq_left hx_a, max_eq_right hx_a, min_eq_right hy_a, max_eq_left hy_a]
              exact ⟨by omega, by omega, by omega, by omega⟩
            rw [← hp_eq_pm] at hmem_u
            rcases mem_insert.mp (hrect_u hmem_u) with h | h
            · exact h.trans hp_eq_pm
            · rcases mem_insert.mp h with h | h
              · have := congrArg Prod.snd h; dsimp at this; omega
              · rw [mem_singleton] at h
                have := congrArg Prod.fst h; rw [L.q'_fst] at this; have := L.p_fst_lt; omega
          have hqr2_x_coord : (qr 2).1 = L.p.1 := by
            have h0 := congrArg Prod.fst hqr0_eq; dsimp at h0
            exact (hqr_fst 2).trans h0
          have hqr2_in_x : qr 2 ∈ x.tree.nodes := by
            have h2_b'' := hqr_mem 2; rw [hb''_tree] at h2_b''
            change qr 2 ∈ subNuTreeVerticalLNodes b'.tree L 1 at h2_b''
            rw [subNuTreeVerticalLNodes_def] at h2_b''
            simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and] at h2_b''
            have h2_b' : qr 2 ∈ b'.tree.nodes := by
              rcases h2_b'' with ⟨hu, _⟩ | ⟨j, hj, heq⟩
              · exact hu
              · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp at *; omega)
                rw [hj0] at heq
                have := congrArg Prod.snd heq; dsimp at this
                have hgt2 : L.p.2 < (qr 2).2 :=
                  hqr1_eq ▸ hqr_mono (show (1 : Fin 3) < 2 by decide)
                have hlt1 : (L.q' ⟨1, by omega⟩).2 < L.p.2 := by
                  have h := hp_eq_pm ▸ hpy_u; exact h
                omega
            rw [hx_eq]; change qr 2 ∈ subNuTreeVerticalLNodes b'.tree L k
            refine mem_union_left _ (mem_sdiff.mpr ⟨h2_b', ?_⟩)
            simp only [mem_image, mem_filter, mem_univ, true_and]; rintro ⟨j, _, hj⟩
            have := congrArg Prod.fst hj; rw [L.q'_fst] at this; have := L.p_fst_lt; omega
          let qx0 : Fin (k + 1) → ℕ × ℕ := fun i ↦ (L.p.1, (L.q' i.rev).2)
          let Tseq_x0 : Fin (k + 1) → NuTree ν :=
            fun i ↦ subNuTreeVerticalLStage b'.tree L (k - i.1) (by omega)
          let q_ext : Fin (k + 2) → ℕ × ℕ := Fin.snoc qx0 (qr 2)
          let Tseq_ext : Fin (k + 2) → NuTree ν := Fin.snoc Tseq_x0 y.tree
          have hqx0_mem : ∀ i : Fin (k + 1), qx0 i ∈ x.tree.nodes := fun i ↦ by
            rw [hx_eq]; change qx0 i ∈ subNuTreeVerticalLNodes b'.tree L k
            rw [subNuTreeVerticalLNodes_def]
            simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and]
            rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi_lt
            · have hl : qx0 (Fin.last k) = L.p := by
                dsimp [qx0]; rw [Fin.rev_last]; exact Prod.ext rfl L.q'_zero_snd
              rw [hl]; refine Or.inl ⟨L.p_mem, fun ⟨j, _, hjp⟩ ↦ ?_⟩
              have := congrArg Prod.fst hjp; rw [L.q'_fst] at this; exact L.p_fst_lt.ne' this
            · have hiv : i.1 < k := hi_lt
              exact Or.inr ⟨⟨k - 1 - i.1, by omega⟩, by dsimp; omega,
                Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2)
                  (Fin.ext (by dsimp [Fin.rev]; omega)))⟩
          have hgoal : IsNuTreeRightInterval x y (k + 1) := by
            refine ⟨by omega, q_ext, Tseq_ext, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
              fun u huX hux huy1 huy2 ↦ ?_,
              by dsimp [Tseq_ext, Tseq_x0]; exact hx_eq.symm,
              by simp [Tseq_ext], fun m ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [q_ext, hqr2_in_x]
              · simp only [q_ext, Fin.snoc_castSucc]; exact hqx0_mem j
            · have hq0 : (q_ext 0).1 = L.p.1 := by simp [q_ext, qx0]
              rw [hq0]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [q_ext, hqr2_x_coord]
              · simp [q_ext, qx0]
            · revert hij; refine Fin.lastCases (fun hij_last ↦ ?_) (fun j₀ hij_cs ↦ ?_) j
              · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hij_last.ne
                simp only [q_ext, Fin.snoc_castSucc, Fin.snoc_last]
                have hle_top : (qx0 i₀).2 ≤ L.p.2 := by
                  dsimp [qx0]; rw [← L.q'_zero_snd]
                  exact L.strictAnti_snd.antitone (Fin.zero_le _)
                exact hle_top.trans_lt (hqr1_eq ▸ hqr_mono (show (1 : Fin 3) < 2 by decide))
              · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last
                  (hij_cs.trans_le (Fin.le_last _)).ne
                simp only [q_ext, Fin.snoc_castSucc, qx0]
                exact L.strictAnti_snd (Fin.rev_lt_rev.mpr
                  (Fin.castSucc_lt_castSucc_iff.mp hij_cs))
            · have hq0_x : (q_ext 0).1 = L.p.1 := by simp [q_ext, qx0]
              have hq0_y : (q_ext 0).2 = (L.q' (Fin.last k)).2 := by
                simp [q_ext, qx0]
              have hqlast : q_ext (Fin.last (k + 1)) = qr 2 := by simp [q_ext]
              rw [hq0_x] at hux; rw [hq0_y] at huy1; rw [hqlast] at huy2
              by_cases hle_p : u.2 ≤ L.p.2
              · rw [hx_eq] at huX; change u ∈ subNuTreeVerticalLNodes b'.tree L k at huX
                rw [subNuTreeVerticalLNodes_def] at huX
                simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and] at huX
                rcases huX with ⟨huB', _⟩ | ⟨j, _, rfl⟩
                · have hmem_r : u ∈ b'.tree.nodes ∩ rectFinset L.p (L.q' (Fin.last k)) := by
                    refine mem_inter.mpr ⟨huB', mem_rectFinset.mpr ?_⟩
                    have hxa : L.p.1 ≤ (L.q' (Fin.last k)).1 := L.q'_fst _ ▸ L.p_fst_lt.le
                    have hya : (L.q' (Fin.last k)).2 ≤ L.p.2 :=
                      L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _)
                    rw [min_eq_left hxa, max_eq_right hxa, min_eq_right hya, max_eq_left hya]
                    exact ⟨hux.symm.le, hux.trans_le hxa, huy1, hle_p⟩
                  rw [L.inter_rect_eq, mem_insert, mem_image] at hmem_r
                  rcases hmem_r with rfl | ⟨j, _, rfl⟩
                  · exact mem_image.mpr ⟨(Fin.last k).castSucc, mem_univ _, by
                      simp [q_ext, qx0, L.q'_zero_snd]⟩
                  · rw [L.q'_fst] at hux; exact (L.p_fst_lt.ne' hux).elim
                · exact mem_image.mpr ⟨j.succ.rev.castSucc, mem_univ _, by simp [q_ext, qx0]⟩
              · have hu_b'' : u ∈ b''.tree.nodes := by
                  rw [hx_eq] at huX; change u ∈ subNuTreeVerticalLNodes b'.tree L k at huX
                  rw [subNuTreeVerticalLNodes_def] at huX
                  simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
                    true_and] at huX
                  rcases huX with ⟨huB', _⟩ | ⟨j, _, rfl⟩
                  · rw [hb''_tree]; change u ∈ subNuTreeVerticalLNodes b'.tree L 1
                    refine mem_union_left _ (mem_sdiff.mpr ⟨huB', ?_⟩)
                    simp only [mem_image, mem_filter, mem_univ, true_and]; rintro ⟨j, _, rfl⟩
                    rw [L.q'_fst] at hux; exact L.p_fst_lt.ne' hux
                  · have := L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le j.succ)
                    omega
                have hlt1 : (L.q' ⟨1, by omega⟩).2 < L.p.2 := by
                  have h := hp_eq_pm ▸ hpy_u; exact h
                have hin := hqr_consec u hu_b'' (by rw [hqr0_eq]; exact hux)
                  (by rw [hqr0_eq]; dsimp; omega) huy2
                rcases mem_image.mp hin with ⟨j, _, rfl⟩
                fin_cases j
                · change ¬ (qr 0).2 ≤ L.p.2 at hle_p
                  rw [hqr0_eq] at hle_p; dsimp at hle_p; omega
                · change ¬ (qr 1).2 ≤ L.p.2 at hle_p
                  rw [hqr1_eq] at hle_p; omega
                · exact mem_image.mpr ⟨Fin.last (k + 1), mem_univ _, by simp [q_ext]⟩
            · refine Fin.lastCases ?_ (fun j ↦ ?_) m
              · have h1 := hsteps_r 1
                change NuTreeRotationStepAt (Tseq_ext (Fin.last k).castSucc)
                  (Tseq_ext (Fin.last k).succ) (q_ext (Fin.last k).castSucc)
                have hts1 : Tseq_ext (Fin.last k).castSucc = b'.tree := by
                  dsimp only [Tseq_ext]; rw [Fin.snoc_castSucc]
                  dsimp only [Tseq_x0]
                  have hsub_zero : ∀ (m : ℕ) (hm : m ≤ k), m = 0 →
                      subNuTreeVerticalLStage b'.tree L m hm = b'.tree := by
                    intro m hm hm0; subst hm0; exact subNuTreeVerticalLStage_zero b'.tree L
                  exact hsub_zero _ _ (by simp)
                have hts2 : Tseq_ext (Fin.last k).succ = y.tree := by
                  rw [Fin.succ_last]; simp [Tseq_ext]
                have hq_last : q_ext (Fin.last k).castSucc = qr 1 := by
                  dsimp only [q_ext]; rw [Fin.snoc_castSucc]
                  dsimp only [qx0]; rw [Fin.rev_last]
                  exact (Prod.ext rfl L.q'_zero_snd :
                    (L.p.1, (L.q' 0).2) = L.p).trans hqr1_eq.symm
                rw [hts1, hts2, hq_last]
                change NuTreeRotationStepAt (Tseq_r 1) (Tseq_r 2) (qr 1) at h1
                simpa [hw_eq, hTr2] using h1
              · let m' : ℕ := k - 1 - j.1
                have hm' : m' < k := by omega
                have hs := rotationStepAt_subNuTreeVerticalLStage b'.tree L hm'
                have h1 : Tseq_ext j.castSucc.castSucc =
                    subNuTreeVerticalLStage b'.tree L (m' + 1) (Nat.succ_le_of_lt hm') := by
                  dsimp only [Tseq_ext]; rw [Fin.snoc_castSucc]
                  dsimp only [Tseq_x0]; congr 1; dsimp [m']; omega
                have h2 : Tseq_ext j.castSucc.succ =
                    subNuTreeVerticalLStage b'.tree L m' hm'.le := by
                  have hcs2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
                  dsimp only [Tseq_ext]; rw [hcs2, Fin.snoc_castSucc]
                  dsimp only [Tseq_x0]; congr 1; dsimp [m']; omega
                have h3 : q_ext j.castSucc.castSucc =
                    (L.p.1, (L.q' ⟨m' + 1, by omega⟩).2) := by
                  dsimp only [q_ext]; rw [Fin.snoc_castSucc]
                  dsimp only [qx0]
                  exact Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2)
                    (Fin.ext (by dsimp [Fin.rev, m']; omega)))
                change NuTreeRotationStepAt (Tseq_ext j.castSucc.castSucc)
                  (Tseq_ext j.castSucc.succ) (q_ext j.castSucc.castSucc)
                rwa [h1, h2, h3]
          exact Or.inr hgoal

end NuTreeLinearClassification

end Papers.arxiv_2305_02250
