module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.RightHalfCantorval

import TauCeti.Topology.ConnectedComponents

/-!
# Affine Right-Half Cantorvals and Gap Packings (`arXiv:2312.13047`, Section 4)

This module constructs the affine rescalings `affineRightHalf a b` of `rightHalfCantorval` and the
countable discrete gap packings `gapBlocks u v` inside any open interval `(u, v)`, used to build
the space $Y \subseteq \mathbb{R}$ in Section 4 Lemma 16:

- `affineRightHalf`, `affineRightHalfHomeomorph`: affine copy of `rightHalfCantorval` on `[a, b]`
  for `a < b`, with singleton endpoint components `{a}` and `{b}`, clopen unique-free-endpoint
  witnesses, and `noFreeEndpointComponents ↥(affineRightHalf a b) = ∅`.
- `gapBlockBounds`, `gapBlocks`: countable discrete family of pairwise-disjoint `affineRightHalf`
  blocks inside `(u, v)` accumulating at both `u` and `v`, so `gapBlocks u v ∪ {u, v}` is closed
  and isolated from `{u, v}` on each individual block.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 4, Lemma 16 (lines 480--495): affine right-half Cantorval blocks filling open gaps.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Affine right-half Cantorval and gap block definitions -/

section GapBlockDefs

/-- Affine rescaling of `rightHalfCantorval` onto `[a, b]`: `(fun t ↦ a + (b - a) * t) ''
rightHalfCantorval`. -/
noncomputable def affineRightHalf (a b : ℝ) : Set ℝ :=
  (fun t : ℝ ↦ a + (b - a) * t) '' rightHalfCantorval

lemma affineRightHalf_def (a b : ℝ) :
    affineRightHalf a b = (fun t : ℝ ↦ a + (b - a) * t) '' rightHalfCantorval := rfl

@[simp, grind =]
lemma mem_affineRightHalf_iff {a b x : ℝ} :
    x ∈ affineRightHalf a b ↔ ∃ t ∈ rightHalfCantorval, a + (b - a) * t = x := Iff.rfl

/-- Endpoint pair `(c_z, d_z)` inside `(u, v)` indexed by `z : ℤ` for `u < v`, where
`L = (v - u) / 2`: for `z = Int.ofNat n`, placed near `v` as
`(v - L * (3/2) * (1/2)^{n+1}, v - L * (1/2)^{n+1})`, accumulating at `v` from the left; for
`z = Int.negSucc n`, placed near `u` as
`(u + L * (1/2)^{n+2}, u + L * (3/2) * (1/2)^{n+2})`, accumulating at `u` from the right. -/
noncomputable def gapBlockBounds (u v : ℝ) : ℤ → ℝ × ℝ
  | Int.ofNat n =>
      let L := (v - u) / 2
      (v - L * (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)), v - L * ((1 / 2 : ℝ) ^ (n + 1)))
  | Int.negSucc n =>
      let L := (v - u) / 2
      (u + L * ((1 / 2 : ℝ) ^ (n + 2)), u + L * (3 / 2 * (1 / 2 : ℝ) ^ (n + 2)))

lemma gapBlockBounds_ofNat (u v : ℝ) (n : ℕ) :
    gapBlockBounds u v (Int.ofNat n) =
      (v - (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)),
        v - (v - u) / 2 * (1 / 2 : ℝ) ^ (n + 1)) := rfl

@[simp, grind =]
lemma gapBlockBounds_natCast (u v : ℝ) (n : ℕ) :
    gapBlockBounds u v (n : ℤ) =
      (v - (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)),
        v - (v - u) / 2 * (1 / 2 : ℝ) ^ (n + 1)) := rfl

@[simp, grind =]
lemma gapBlockBounds_negSucc (u v : ℝ) (n : ℕ) :
    gapBlockBounds u v (Int.negSucc n) =
      (u + (v - u) / 2 * (1 / 2 : ℝ) ^ (n + 2),
        u + (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (n + 2))) := rfl

/-- Single indexed `affineRightHalf` block inside `(u, v)`. -/
noncomputable def gapBlockAt (u v : ℝ) (z : ℤ) : Set ℝ :=
  affineRightHalf (gapBlockBounds u v z).1 (gapBlockBounds u v z).2

lemma gapBlockAt_def (u v : ℝ) (z : ℤ) :
    gapBlockAt u v z = affineRightHalf (gapBlockBounds u v z).1 (gapBlockBounds u v z).2 := rfl

/-- Countable discrete packing of `affineRightHalf` blocks inside `(u, v)` accumulating at both `u`
and `v`. -/
noncomputable def gapBlocks (u v : ℝ) : Set ℝ :=
  ⋃ z : ℤ, gapBlockAt u v z

lemma gapBlocks_def (u v : ℝ) : gapBlocks u v = ⋃ z : ℤ, gapBlockAt u v z := rfl

@[simp, grind =]
lemma mem_gapBlocks_iff {u v x : ℝ} :
    x ∈ gapBlocks u v ↔ ∃ z : ℤ, x ∈ gapBlockAt u v z := mem_iUnion

end GapBlockDefs

end Papers.arxiv_2312_13047

public section

namespace Papers.arxiv_2312_13047

section AffineRightHalfProps

lemma affineRightHalf_subset_Icc {a b : ℝ} (hab : a ≤ b) :
    affineRightHalf a b ⊆ Icc a b := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨ht0, ht1⟩ := (mem_rightHalfCantorval_iff.mp ht).1
  exact ⟨by nlinarith, by nlinarith⟩

lemma left_mem_affineRightHalf (a b : ℝ) : a ∈ affineRightHalf a b :=
  ⟨0, zero_mem_rightHalfCantorval, by ring⟩

lemma right_mem_affineRightHalf (a b : ℝ) : b ∈ affineRightHalf a b :=
  ⟨1, one_mem_rightHalfCantorval, by ring⟩

/-- Every affine rescaling `affineRightHalf a b` is compact in $\mathbb{R}$. -/
theorem isCompact_affineRightHalf (a b : ℝ) : IsCompact (affineRightHalf a b) :=
  isCompact_rightHalfCantorval.image (by fun_prop)

/-- Canonical affine homeomorphism `↥rightHalfCantorval ≃ₜ ↥(affineRightHalf a b)` for `a < b`. -/
noncomputable def affineRightHalfHomeomorph {a b : ℝ} (hab : a < b) :
    ↥rightHalfCantorval ≃ₜ ↥(affineRightHalf a b) where
  toFun t := ⟨a + (b - a) * t.1, ⟨t.1, t.2, rfl⟩⟩
  invFun y := ⟨(y.1 - a) / (b - a), by
    obtain ⟨t, ht, hty⟩ := y.2
    have hpos : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have heq : (y.1 - a) / (b - a) = t := by rw [← hty]; field_simp [hpos]; ring
    exact heq ▸ ht⟩
  left_inv t := by
    ext
    have hpos : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    dsimp only
    field_simp [hpos]
    ring
  right_inv y := by
    ext
    have hpos : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    dsimp only
    field_simp [hpos]
    ring
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val.sub continuous_const).div_const _) _

@[simp, grind =]
lemma coe_affineRightHalfHomeomorph {a b : ℝ} (hab : a < b) (t : ↥rightHalfCantorval) :
    ((affineRightHalfHomeomorph hab t : ↥(affineRightHalf a b)) : ℝ) = a + (b - a) * t.1 := rfl

lemma connectedComponentIn_affineRightHalf_left {a b : ℝ} (hab : a < b) :
    connectedComponentIn (affineRightHalf a b) a = {a} := by
  have he : ∀ t : ↥rightHalfCantorval,
      ((affineRightHalfHomeomorph hab t : ↥(affineRightHalf a b)) : ℝ) =
        (fun s : ℝ ↦ a + (b - a) * s) t.1 := fun _ ↦ rfl
  have himg := image_connectedComponentIn_of_homeomorph (f := fun s : ℝ ↦ a + (b - a) * s)
    (affineRightHalfHomeomorph hab) he zero_mem_rightHalfCantorval
  rw [connectedComponentIn_rightHalfCantorval_zero, image_singleton] at himg
  simpa using himg.symm

lemma connectedComponentIn_affineRightHalf_right {a b : ℝ} (hab : a < b) :
    connectedComponentIn (affineRightHalf a b) b = {b} := by
  have he : ∀ t : ↥rightHalfCantorval,
      ((affineRightHalfHomeomorph hab t : ↥(affineRightHalf a b)) : ℝ) =
        (fun s : ℝ ↦ a + (b - a) * s) t.1 := fun _ ↦ rfl
  have himg := image_connectedComponentIn_of_homeomorph (f := fun s : ℝ ↦ a + (b - a) * s)
    (affineRightHalfHomeomorph hab) he one_mem_rightHalfCantorval
  rw [connectedComponentIn_rightHalfCantorval_one, image_singleton] at himg
  have hb : a + (b - a) * 1 = b := by ring
  rw [hb] at himg
  exact himg.symm

/-- For `a < b`, every nonempty clopen subset of `↥(affineRightHalf a b)` contains a nontrivial
connected component with a unique free endpoint. -/
theorem affineRightHalf_clopen_unique_free {a b : ℝ} (hab : a < b)
    (W : Set ↥(affineRightHalf a b)) (hWne : W.Nonempty) (hW : IsClopen W) :
    ∃ x : ↥(affineRightHalf a b), connectedComponent x ⊆ W ∧
      (connectedComponent x).Nontrivial ∧
      ∃! e : ↥(affineRightHalf a b), IsFreeEndpoint (connectedComponent x) e := by
  let φ := affineRightHalfHomeomorph hab
  obtain ⟨y, hyW⟩ := hWne
  have hpre_ne : (φ ⁻¹' W).Nonempty := ⟨φ.symm y, by simp [hyW]⟩
  have hpre_cl : IsClopen (φ ⁻¹' W) := hW.preimage φ.continuous
  obtain ⟨t, ht_sub, ht_nt, e₀, he₀, he₀_u⟩ :=
    rightHalfCantorval_clopen_unique_free (φ ⁻¹' W) hpre_ne hpre_cl
  refine ⟨φ t, ?_, ?_, φ e₀, ?_, ?_⟩
  · rw [← φ.image_connectedComponent]
    exact image_subset_iff.mpr ht_sub
  · rw [← φ.image_connectedComponent]
    exact ht_nt.image φ.injective
  · rw [← φ.image_connectedComponent]
    exact (homeomorph_isFreeEndpoint_iff φ).mpr he₀
  · intro e he
    have he_pre : IsFreeEndpoint (connectedComponent t) (φ.symm e) := by
      refine (homeomorph_isFreeEndpoint_iff φ).mp ?_
      rw [φ.image_connectedComponent, φ.apply_symm_apply]
      exact he
    have hsymm := he₀_u (φ.symm e) he_pre
    exact (φ.apply_symm_apply e).symm.trans (congrArg φ hsymm)

/-- For `a < b`, `affineRightHalf a b` has no nontrivial components without free endpoints. -/
theorem affineRightHalf_noFreeEndpointComponents {a b : ℝ} (hab : a < b) :
    noFreeEndpointComponents ↥(affineRightHalf a b) = ∅ := by
  ext D
  simp only [mem_noFreeEndpointComponents_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro hnt
  let φ := affineRightHalfHomeomorph hab
  obtain ⟨y, hy⟩ := D.exists_eq_connectedComponent
  let C : ComponentSpace ↥rightHalfCantorval := ComponentSpace.ofPoint (φ.symm y)
  have hCD : φ '' C.toSet = D.toSet := by
    simp only [C, ComponentSpace.toSet_ofPoint, hy, φ.image_connectedComponent,
      φ.apply_symm_apply]
  have hC_nt : C.toSet.Nontrivial := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    have huC : φ.symm u ∈ C.toSet := by
      have : φ (φ.symm u) ∈ φ '' C.toSet := by rw [φ.apply_symm_apply, hCD]; exact hu
      exact ( φ.injective.mem_set_image ).mp this
    have hvC : φ.symm v ∈ C.toSet := by
      have : φ (φ.symm v) ∈ φ '' C.toSet := by rw [φ.apply_symm_apply, hCD]; exact hv
      exact ( φ.injective.mem_set_image ).mp this
    exact ⟨φ.symm u, huC, φ.symm v, hvC,
      fun h ↦ huv (by rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v, h])⟩
  have hnot_mem : C ∉ noFreeEndpointComponents ↥rightHalfCantorval := by
    rw [rightHalfCantorval_noFreeEndpointComponents]; exact notMem_empty C
  simp only [mem_noFreeEndpointComponents_iff, not_and, not_not] at hnot_mem
  obtain ⟨e₀, he₀⟩ := hnot_mem hC_nt
  exact ⟨φ e₀, hCD ▸ (homeomorph_isFreeEndpoint_iff φ).mpr he₀⟩

lemma exists_affineRightHalf_compl_point {a b : ℝ} (hab : a < b) :
    ∃ w ∈ Ioo a b, w ∉ affineRightHalf a b := by
  refine ⟨a + (b - a) * (2 / 5), ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨t, ht, heq⟩
  have hpos : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have ht_eq : t = 2 / 5 := by apply mul_left_cancel₀ hpos; linarith
  exact (mem_rightHalfCantorval_iff.mp ht).2 1 (ht_eq ▸ ⟨by norm_num, by norm_num⟩)

end AffineRightHalfProps

/-! ### Bounds, disjointness, and accumulation of `gapBlocks` -/

section GapBlocksProps

lemma gapBlockBounds_lt {u v : ℝ} (huv : u < v) :
    ∀ z : ℤ, u < (gapBlockBounds u v z).1 ∧
      (gapBlockBounds u v z).1 < (gapBlockBounds u v z).2 ∧
      (gapBlockBounds u v z).2 < v
  | Int.ofNat n => by
      simp only [gapBlockBounds_ofNat]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le n))
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  | Int.negSucc n => by
      simp only [gapBlockBounds_negSucc]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
        have h2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        rw [← h2]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma gapBlockBounds_strictMono {u v : ℝ} (huv : u < v) :
    ∀ {z₁ z₂ : ℤ}, z₁ < z₂ → (gapBlockBounds u v z₁).2 < (gapBlockBounds u v z₂).1 := by
  intro z₁ z₂ hz
  have hL : 0 < (v - u) / 2 := by linarith
  rcases z₁ with m | m <;> rcases z₂ with n | n
  · change (m : ℤ) < (n : ℤ) at hz
    simp only [gapBlockBounds_ofNat]
    have hmn : m < n := by omega
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hstep : 3 / 2 * (1 / 2 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith
    nlinarith
  · change (m : ℤ) < Int.negSucc n at hz
    omega
  · simp only [gapBlockBounds_negSucc, gapBlockBounds_ofNat]
    have hpow_m : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
      have h2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [← h2]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_n : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le n))
    nlinarith
  · simp only [gapBlockBounds_negSucc]
    have hnm : n < m := by omega
    have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (n + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have hstep : 3 / 2 * (1 / 2 : ℝ) ^ (n + 3) < (1 / 2 : ℝ) ^ (n + 2) := by
      rw [pow_succ]; linarith
    nlinarith

lemma gapBlockAt_subset_Icc {u v : ℝ} (huv : u < v) (z : ℤ) :
    gapBlockAt u v z ⊆ Icc (gapBlockBounds u v z).1 (gapBlockBounds u v z).2 :=
  affineRightHalf_subset_Icc (gapBlockBounds_lt huv z).2.1.le

lemma gapBlocks_subset_Ioo {u v : ℝ} (huv : u < v) :
    gapBlocks u v ⊆ Ioo u v := by
  intro x hx
  obtain ⟨z, hz⟩ := mem_gapBlocks_iff.mp hx
  have hcc := gapBlockAt_subset_Icc huv z hz
  have hlt := gapBlockBounds_lt huv z
  exact ⟨hlt.1.trans_le hcc.1, hcc.2.trans_lt hlt.2.2⟩

lemma exists_isolating_Ioo_gapBlockAt {u v : ℝ} (huv : u < v) (z : ℤ) :
    ∃ p q : ℝ, u < p ∧ p < (gapBlockBounds u v z).1 ∧
      (gapBlockBounds u v z).2 < q ∧ q < v ∧
      gapBlocks u v ∩ Ioo p q = gapBlockAt u v z := by
  have hz_prev : (gapBlockBounds u v (z - 1)).2 < (gapBlockBounds u v z).1 :=
    gapBlockBounds_strictMono huv (by omega)
  have hz_next : (gapBlockBounds u v z).2 < (gapBlockBounds u v (z + 1)).1 :=
    gapBlockBounds_strictMono huv (by omega)
  have hprev_lt := gapBlockBounds_lt huv (z - 1)
  have hnext_lt := gapBlockBounds_lt huv (z + 1)
  let p := ((gapBlockBounds u v (z - 1)).2 + (gapBlockBounds u v z).1) / 2
  let q := ((gapBlockBounds u v z).2 + (gapBlockBounds u v (z + 1)).1) / 2
  refine ⟨p, q, by dsimp only [p]; linarith [hprev_lt.1, hprev_lt.2.1],
    by dsimp only [p]; linarith, by dsimp only [q]; linarith,
    by dsimp only [q]; linarith [hnext_lt.2.1, hnext_lt.2.2], ?_⟩
  refine Subset.antisymm ?_ fun x hx ↦ ⟨mem_gapBlocks_iff.mpr ⟨z, hx⟩, ?_⟩
  · rintro x ⟨hx_gap, hpq⟩
    obtain ⟨w, hw⟩ := mem_gapBlocks_iff.mp hx_gap
    rcases lt_trichotomy w z with hwz | rfl | hzw
    · have hw_le : w ≤ z - 1 := Int.le_sub_one_of_lt hwz
      have hd_le : (gapBlockBounds u v w).2 ≤ (gapBlockBounds u v (z - 1)).2 := by
        rcases eq_or_lt_of_le hw_le with rfl | hlt
        · exact le_rfl
        · exact (gapBlockBounds_strictMono huv hlt).le.trans
            (gapBlockBounds_lt huv (z - 1)).2.1.le
      have hx_le := (gapBlockAt_subset_Icc huv w hw).2
      dsimp only [p] at hpq
      linarith [hpq.1]
    · exact hw
    · have hz1_le : z + 1 ≤ w := Int.add_one_le_of_lt hzw
      have hc_ge : (gapBlockBounds u v (z + 1)).1 ≤ (gapBlockBounds u v w).1 := by
        rcases eq_or_lt_of_le hz1_le with rfl | hlt
        · exact le_rfl
        · exact (gapBlockBounds_lt huv (z + 1)).2.1.le.trans
            (gapBlockBounds_strictMono huv hlt).le
      have hx_ge := (gapBlockAt_subset_Icc huv w hw).1
      dsimp only [q] at hpq
      linarith [hpq.2]
  · have hcc := gapBlockAt_subset_Icc huv z hx
    exact ⟨by dsimp only [p]; linarith [hcc.1], by dsimp only [q]; linarith [hcc.2]⟩

/-- For `u < v`, the union `gapBlocks u v ∪ {u, v}` is closed in $\mathbb{R}$. -/
theorem isClosed_gapBlocks_union_endpoints {u v : ℝ} (huv : u < v) :
    IsClosed (gapBlocks u v ∪ {u, v}) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨hx_not_gap, hxu, hxv⟩ := hx
  by_cases hx_out : x ∉ Icc u v
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx_out
    rcases hx_out with hlt | hgt
    · refine ⟨u - x, sub_pos.mpr hlt, fun y hy hmem ↦ ?_⟩
      rw [Real.ball_eq_Ioo] at hy
      rcases hmem with hy_gap | rfl | rfl
      · linarith [(gapBlocks_subset_Ioo huv hy_gap).1, hy.2]
      · linarith [hy.2]
      · linarith [hy.2]
    · refine ⟨x - v, sub_pos.mpr hgt, fun y hy hmem ↦ ?_⟩
      rw [Real.ball_eq_Ioo] at hy
      rcases hmem with hy_gap | rfl | rfl
      · linarith [(gapBlocks_subset_Ioo huv hy_gap).2, hy.1]
      · linarith [hy.1]
      · linarith [hy.1]
  · push Not at hx_out
    have hx_oo : x ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hx_out.1 (Ne.symm hxu), lt_of_le_of_ne hx_out.2 hxv⟩
    have hfin : ({z : ℤ | ¬ Disjoint (gapBlockAt u v z)
        (Icc ((u + x) / 2) ((x + v) / 2))}).Finite := by
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one
        (div_pos (sub_pos.mpr hx_oo.1) (sub_pos.mpr huv)) (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one
        (div_pos (sub_pos.mpr hx_oo.2) (sub_pos.mpr huv)) (show (1 / 2 : ℝ) < 1 by norm_num)
      refine (finite_Icc (-(N₁ : ℤ) - 2) ((N₂ : ℤ) + 2)).subset fun z hz ↦ ?_
      change ¬ Disjoint (gapBlockAt u v z) (Icc ((u + x) / 2) ((x + v) / 2)) at hz
      rw [not_disjoint_iff] at hz
      obtain ⟨y, hy_blk, hy_cc⟩ := hz
      have hy_bds := gapBlockAt_subset_Icc huv z hy_blk
      rcases z with n | n
      · have hcast : Int.ofNat n = (n : ℤ) := rfl
        simp only [mem_Icc, hcast]
        refine ⟨by omega, ?_⟩
        by_contra hgt
        push Not at hgt
        have hn : N₂ + 1 ≤ n := by omega
        have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N₂ + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simp only [gapBlockBounds_ofNat] at hy_bds
        rw [lt_div_iff₀ (sub_pos.mpr huv)] at hN₂
        have hmul : (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)) ≤
            (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (N₂ + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            (by linarith)
        have hpow_eq : (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (N₂ + 2)) =
            (3 / 16) * ((1 / 2 : ℝ) ^ N₂ * (v - u)) := by rw [pow_succ, pow_succ]; ring
        have hpos_p : 0 < (1 / 2 : ℝ) ^ N₂ * (v - u) :=
          mul_pos (by positivity) (sub_pos.mpr huv)
        linarith [hy_bds.1, hy_cc.2, hmul, hpow_eq, hN₂, hpos_p]
      · simp only [mem_Icc]
        refine ⟨?_, by omega⟩
        by_contra hlt
        push Not at hlt
        have hn : N₁ ≤ n := by omega
        have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (N₁ + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simp only [gapBlockBounds_negSucc] at hy_bds
        rw [lt_div_iff₀ (sub_pos.mpr huv)] at hN₁
        have hmul : (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (n + 2)) ≤
            (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (N₁ + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            (by linarith)
        have hpow_eq : (v - u) / 2 * (3 / 2 * (1 / 2 : ℝ) ^ (N₁ + 2)) =
            (3 / 16) * ((1 / 2 : ℝ) ^ N₁ * (v - u)) := by rw [pow_succ, pow_succ]; ring
        have hpos_p : 0 < (1 / 2 : ℝ) ^ N₁ * (v - u) :=
          mul_pos (by positivity) (sub_pos.mpr huv)
        linarith [hy_bds.2, hy_cc.1, hmul, hpow_eq, hN₁, hpos_p]
    let F : Set ℝ := ⋃ z ∈ hfin.toFinset, gapBlockAt u v z
    have hF_closed : IsClosed F :=
      hfin.toFinset.finite_toSet.isClosed_biUnion fun z _ ↦
        (isCompact_affineRightHalf _ _).isClosed
    have hx_not_F : x ∉ F := fun hxF ↦ by
      simp only [F, mem_iUnion] at hxF
      obtain ⟨z, _, hxz⟩ := hxF
      exact hx_not_gap (mem_gapBlocks_iff.mpr ⟨z, hxz⟩)
    obtain ⟨δ, hδ0, hδ_F⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl x hx_not_F
    let r := min δ (min (x - (u + x) / 2) ((x + v) / 2 - x))
    have hr0 : 0 < r := lt_min hδ0 (lt_min (by linarith [hx_oo.1]) (by linarith [hx_oo.2]))
    refine ⟨r, hr0, fun y hy hmem ↦ ?_⟩
    rw [Real.ball_eq_Ioo] at hy
    have hr1 : r ≤ δ := min_le_left _ _
    have hr2 : r ≤ x - (u + x) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ (x + v) / 2 - x := (min_le_right _ _).trans (min_le_right _ _)
    rcases hmem with hy_gap | rfl | rfl
    · obtain ⟨z, hyz⟩ := mem_gapBlocks_iff.mp hy_gap
      have hy_cc : y ∈ Icc ((u + x) / 2) ((x + v) / 2) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hz_mem : z ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr (not_disjoint_iff.mpr ⟨y, hyz, hy_cc⟩)
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hδ_F hy_ball (mem_biUnion hz_mem hyz)
    · linarith [hy.1, hx_oo.1]
    · linarith [hy.2, hx_oo.2]

lemma exists_gapBlockAt_subset_Ioo_left {u v : ℝ} (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℤ, gapBlockAt u v z ⊆ Ioo u (u + δ) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr huv))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨Int.negSucc n, fun x hx ↦ ?_⟩
  have hcc := gapBlockAt_subset_Icc huv (Int.negSucc n) hx
  have hlt := gapBlockBounds_lt huv (Int.negSucc n)
  simp only [gapBlockBounds_negSucc] at hcc
  rw [lt_div_iff₀ (sub_pos.mpr huv)] at hn
  have hpow : (1 / 2 : ℝ) ^ (n + 2) = (1 / 4) * (1 / 2 : ℝ) ^ n := by
    rw [pow_succ, pow_succ]; ring
  exact ⟨hlt.1.trans_le hcc.1, by nlinarith [hcc.2, hpow, hn]⟩

lemma exists_gapBlockAt_subset_Ioo_right {u v : ℝ} (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℤ, gapBlockAt u v z ⊆ Ioo (v - δ) v := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr huv))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨Int.ofNat n, fun x hx ↦ ?_⟩
  have hcc := gapBlockAt_subset_Icc huv (Int.ofNat n) hx
  have hlt := gapBlockBounds_lt huv (Int.ofNat n)
  simp only [gapBlockBounds_ofNat] at hcc
  rw [lt_div_iff₀ (sub_pos.mpr huv)] at hn
  have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) * (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]; ring
  exact ⟨by nlinarith [hcc.1, hpow, hn], hcc.2.trans_lt hlt.2.2⟩

lemma exists_gapBlocks_compl_left {u v : ℝ} (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo u (min v (u + δ)), w ∉ gapBlocks u v := by
  obtain ⟨z, hz_sub⟩ := exists_gapBlockAt_subset_Ioo_left huv (lt_min (sub_pos.mpr huv) hδ)
  obtain ⟨p, q, hup, hp1, h2q, hqv, hisol⟩ := exists_isolating_Ioo_gapBlockAt huv z
  obtain ⟨w, hw_oo, hw_not⟩ := exists_affineRightHalf_compl_point (gapBlockBounds_lt huv z).2.1
  have hw_Ioo_pq : w ∈ Ioo p q := ⟨hp1.trans hw_oo.1, hw_oo.2.trans h2q⟩
  have hw_not_gaps : w ∉ gapBlocks u v := fun hmem ↦ by
    have hw_blk : w ∈ gapBlockAt u v z := hisol ▸ ⟨hmem, hw_Ioo_pq⟩
    exact hw_not hw_blk
  have hc_mem : (gapBlockBounds u v z).1 ∈ gapBlockAt u v z := left_mem_affineRightHalf _ _
  have hd_mem : (gapBlockBounds u v z).2 ∈ gapBlockAt u v z := right_mem_affineRightHalf _ _
  have hd_lt : (gapBlockBounds u v z).2 < u + min (v - u) δ := (hz_sub hd_mem).2
  refine ⟨w, ⟨(hz_sub hc_mem).1.trans hw_oo.1, lt_min ?_ ?_⟩, hw_not_gaps⟩
  · linarith [hw_oo.2, hd_lt, min_le_left (v - u) δ]
  · linarith [hw_oo.2, hd_lt, min_le_right (v - u) δ]

lemma exists_gapBlocks_compl_right {u v : ℝ} (huv : u < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo (max u (v - δ)) v, w ∉ gapBlocks u v := by
  obtain ⟨z, hz_sub⟩ := exists_gapBlockAt_subset_Ioo_right huv (lt_min (sub_pos.mpr huv) hδ)
  obtain ⟨p, q, hup, hp1, h2q, hqv, hisol⟩ := exists_isolating_Ioo_gapBlockAt huv z
  obtain ⟨w, hw_oo, hw_not⟩ := exists_affineRightHalf_compl_point (gapBlockBounds_lt huv z).2.1
  have hw_Ioo_pq : w ∈ Ioo p q := ⟨hp1.trans hw_oo.1, hw_oo.2.trans h2q⟩
  have hw_not_gaps : w ∉ gapBlocks u v := fun hmem ↦ by
    have hw_blk : w ∈ gapBlockAt u v z := hisol ▸ ⟨hmem, hw_Ioo_pq⟩
    exact hw_not hw_blk
  have hc_mem : (gapBlockBounds u v z).1 ∈ gapBlockAt u v z := left_mem_affineRightHalf _ _
  have hd_mem : (gapBlockBounds u v z).2 ∈ gapBlockAt u v z := right_mem_affineRightHalf _ _
  have hc_gt : v - min (v - u) δ < (gapBlockBounds u v z).1 := (hz_sub hc_mem).1
  refine ⟨w, ⟨max_lt ?_ ?_, hw_oo.2.trans (hz_sub hd_mem).2⟩, hw_not_gaps⟩
  · linarith [hw_oo.1, hc_gt, min_le_left (v - u) δ]
  · linarith [hw_oo.1, hc_gt, min_le_right (v - u) δ]

end GapBlocksProps

end Papers.arxiv_2312_13047

end
