module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplaneAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1b): Halfplane Irreducibility and Facts 3.1–3.2

This module formalizes union-redundancy, irreducibility, the exclusive boundary-ball lemma, and
Facts 3.1–3.2 of Section 3 (`main.tex:459-533`):

* `IsRedundant`, `IsIrreducible`, `exists_irreducible_subset_same_union`,
  `isMinSetCover_irreducible`.
* `IsRedundantInterLiteral` and `fact_2propR_inter_counterexample` documenting the typographical
  `\bigcap` vs. `\bigcup` slip at `main.tex:460`.
* `exists_exclusive_boundary_ball` and `halfplane_eq_of_local_equiv`.
* `fact_2propR` (**Fact 3.1**, `main.tex:465-491`) and `fact_2propH` (**Fact 3.2**,
  `main.tex:493-533`).
-/

public section

namespace Papers.arxiv_2305_03985

/-! ### Redundancy, Irreducibility, and Counterexample to `main.tex:460` -/

/-- A halfplane `H ∈ R` is *redundant* in `R` if removing `H` does not change the union `⋃ R`
(the intended union-redundancy used throughout Section 3; see `## Formalization Notes` regarding
the typographical `\bigcap` at `main.tex:460`). -/
@[expose] def IsRedundant (H : Halfplane) (R : Finset Halfplane) : Prop :=
  H ∈ R ∧ hpUnion (fsetErase R H) = hpUnion R

/-- A finite family `R` of halfplanes is *irreducible* if no halfplane in `R` is redundant
(`main.tex:461`). -/
@[expose] def IsIrreducible (R : Finset Halfplane) : Prop :=
  ∀ H ∈ R, ¬ IsRedundant H R

theorem isRedundant_iff_subset {H : Halfplane} {R : Finset Halfplane} (hH : H ∈ R) :
    IsRedundant H R ↔ (H : Set (Point 2)) ⊆ hpUnion (fsetErase R H) := by
  classical
  rw [IsRedundant, fsetErase_eq_erase]
  constructor
  · intro ⟨_, heq⟩ p hp
    rw [heq]
    exact mem_hpUnion_iff.mpr ⟨H, hH, hp⟩
  · intro hsub
    refine ⟨hH, Set.Subset.antisymm (hpUnion_mono (Finset.erase_subset H R)) ?_⟩
    intro p hp
    obtain ⟨K, hKR, hpK⟩ := mem_hpUnion_iff.mp hp
    by_cases hKH : K = H
    · subst hKH; exact hsub hpK
    · exact mem_hpUnion_iff.mpr ⟨K, Finset.mem_erase.mpr ⟨hKH, hKR⟩, hpK⟩

theorem isIrreducible_subset {R₁ R₂ : Finset Halfplane} (hsub : R₁ ⊆ R₂)
    (hirr : IsIrreducible R₂) : IsIrreducible R₁ := by
  classical
  intro H hH hred
  refine hirr H (hsub hH) ?_
  rw [isRedundant_iff_subset (hsub hH), fsetErase_eq_erase]
  rw [isRedundant_iff_subset hH, fsetErase_eq_erase] at hred
  exact hred.trans (hpUnion_mono (Finset.erase_subset_erase H hsub))

/-- Every finite family of halfplanes admits an irreducible subset with the same union. -/
theorem exists_irreducible_subset_same_union (R : Finset Halfplane) :
    ∃ R' ⊆ R, IsIrreducible R' ∧ hpUnion R' = hpUnion R := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hirr : IsIrreducible R
    · exact ⟨R, subset_rfl, hirr, rfl⟩
    · unfold IsIrreducible at hirr
      push Not at hirr
      obtain ⟨H, hHR, hred⟩ := hirr
      have hlt : (R.erase H).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hHR
      obtain ⟨R', hR'sub, hR'irr, hR'u⟩ := ih (R.erase H).card hlt (R.erase H) rfl
      have hred_eq : hpUnion (R.erase H) = hpUnion R := by
        simpa [fsetErase_eq_erase] using hred.2
      exact ⟨R', hR'sub.trans (Finset.erase_subset H R), hR'irr, hR'u.trans hred_eq⟩

/-- Every minimum-size halfplane set cover of `S` is irreducible. -/
theorem isMinSetCover_irreducible {S : Finset (Point 2)} {H Z : Finset Halfplane}
    (hmin : IsMinSetCover S H Z) : IsIrreducible Z := by
  classical
  intro K hKZ hred
  have hred_eq : hpUnion (Z.erase K) = hpUnion Z := by
    simpa [fsetErase_eq_erase] using hred.2
  have hcov' : IsSetCover S (Z.erase K) := by
    intro p hp
    obtain ⟨J, hJZ, hpJ⟩ := hmin.2.1 p hp
    have hpU : p ∈ hpUnion (Z.erase K) := by
      rw [hred_eq]
      exact mem_hpUnion_iff.mpr ⟨J, hJZ, hpJ⟩
    exact mem_hpUnion_iff.mp hpU
  have hle := hmin.2.2 (Z.erase K) ((Finset.erase_subset K Z).trans hmin.1) hcov'
  have hlt := Finset.card_erase_lt_of_mem hKZ
  omega

/-- Literal intersection-redundancy printed at `main.tex:460`
(`\bigcap R = \bigcap (R \setminus {H})`), recorded to state the counterexample below. -/
@[expose] def IsRedundantInterLiteral (H : Halfplane) (R : Finset Halfplane) : Prop :=
  H ∈ R ∧ hpInter (fsetErase R H) = hpInter R

/-- **Counterexample to the literal `\bigcap` definition at `main.tex:460`**:
For `R = {x ≥ 0, y ≥ 0, x + y ≥ 1}`, every halfplane is non-redundant under intersection-redundancy
and `⋃ R ≠ ℝ²`, yet replacing `x + y ≥ 1` with `x + y ≥ 2` produces a distinct halfplane `H'` with
the exact same union `⋃ R' = ⋃ R`, falsifying Fact 3.1(i). -/
theorem fact_2propR_inter_counterexample :
    ∃ (R : Finset Halfplane) (H H' : Halfplane),
      (∀ K ∈ R, ¬ IsRedundantInterLiteral K R) ∧
      hpUnion R ≠ Set.univ ∧
      H ∈ R ∧ H' ≠ H ∧
      hpUnion R = hpUnion (fsetInsert H' (fsetErase R H)) := by
  classical
  let H1 : Halfplane := Halfplane.ofLinear 1 0 0 (by norm_num)
  let H2 : Halfplane := Halfplane.ofLinear 0 1 0 (by norm_num)
  let H3 : Halfplane := Halfplane.ofLinear 1 1 (-1) (by norm_num)
  let H3' : Halfplane := Halfplane.ofLinear 1 1 (-2) (by norm_num)
  have h1_iff : ∀ p : Point 2, p ∈ H1 ↔ 0 ≤ p 0 := fun p ↦ by
    simp [H1, Halfplane.mem_ofLinear_iff]
  have h2_iff : ∀ p : Point 2, p ∈ H2 ↔ 0 ≤ p 1 := fun p ↦ by
    simp [H2, Halfplane.mem_ofLinear_iff]
  have h3_iff : ∀ p : Point 2, p ∈ H3 ↔ 1 ≤ p 0 + p 1 := fun p ↦ by
    simp only [H3, Halfplane.mem_ofLinear_iff, one_mul]
    constructor <;> intro h <;> linarith
  have h3'_iff : ∀ p : Point 2, p ∈ H3' ↔ 2 ≤ p 0 + p 1 := fun p ↦ by
    simp only [H3', Halfplane.mem_ofLinear_iff, one_mul]
    constructor <;> intro h <;> linarith
  have h12 : H1 ≠ H2 := fun h ↦ by
    have := (h1_iff (mkPt2 1 (-1))).mpr (by norm_num)
    rw [h, h2_iff] at this; norm_num at this
  have h13 : H1 ≠ H3 := fun h ↦ by
    have := (h1_iff (mkPt2 0 0)).mpr (by norm_num)
    rw [h, h3_iff] at this; norm_num at this
  have h23 : H2 ≠ H3 := fun h ↦ by
    have := (h2_iff (mkPt2 0 0)).mpr (by norm_num)
    rw [h, h3_iff] at this; norm_num at this
  have h3'3 : H3' ≠ H3 := fun h ↦ by
    have := (h3_iff (mkPt2 1 0)).mpr (by norm_num)
    rw [← h, h3'_iff] at this; norm_num at this
  let R : Finset Halfplane := toFset [H1, H2, H3]
  have hmemR : ∀ K, K ∈ R ↔ K = H1 ∨ K = H2 ∨ K = H3 := fun K ↦ by
    simp [R]
  refine ⟨R, H3, H3', ?_, ?_, (hmemR H3).mpr (Or.inr (Or.inr rfl)), h3'3, ?_⟩
  · intro K hK ⟨_, heq⟩
    rw [fsetErase_eq_erase] at heq
    rcases (hmemR K).mp hK with rfl | rfl | rfl
    · have hmem : mkPt2 (-1) 3 ∈ hpInter (R.erase H1) := by
        rw [mem_hpInter_iff]
        intro J hJ
        obtain ⟨hne, hJR⟩ := Finset.mem_erase.mp hJ
        rcases (hmemR J).mp hJR with rfl | rfl | rfl
        · exact (hne rfl).elim
        · rw [h2_iff]; norm_num
        · rw [h3_iff]; norm_num
      rw [heq, mem_hpInter_iff] at hmem
      have := (h1_iff (mkPt2 (-1) 3)).mp (hmem H1 ((hmemR H1).mpr (Or.inl rfl)))
      norm_num at this
    · have hmem : mkPt2 3 (-1) ∈ hpInter (R.erase H2) := by
        rw [mem_hpInter_iff]
        intro J hJ
        obtain ⟨hne, hJR⟩ := Finset.mem_erase.mp hJ
        rcases (hmemR J).mp hJR with rfl | rfl | rfl
        · rw [h1_iff]; norm_num
        · exact (hne rfl).elim
        · rw [h3_iff]; norm_num
      rw [heq, mem_hpInter_iff] at hmem
      have := (h2_iff (mkPt2 3 (-1))).mp (hmem H2 ((hmemR H2).mpr (Or.inr (Or.inl rfl))))
      norm_num at this
    · have hmem : mkPt2 0 0 ∈ hpInter (R.erase H3) := by
        rw [mem_hpInter_iff]
        intro J hJ
        obtain ⟨hne, hJR⟩ := Finset.mem_erase.mp hJ
        rcases (hmemR J).mp hJR with rfl | rfl | rfl
        · rw [h1_iff]; norm_num
        · rw [h2_iff]; norm_num
        · exact (hne rfl).elim
      rw [heq, mem_hpInter_iff] at hmem
      have := (h3_iff (mkPt2 0 0)).mp (hmem H3 ((hmemR H3).mpr (Or.inr (Or.inr rfl))))
      norm_num at this
  · intro huniv
    have hmem : mkPt2 (-1) (-1) ∈ hpUnion R := by
      rw [huniv]; trivial
    obtain ⟨J, hJ, hpJ⟩ := mem_hpUnion_iff.mp hmem
    rcases (hmemR J).mp hJ with rfl | rfl | rfl
    · rw [h1_iff] at hpJ; norm_num at hpJ
    · rw [h2_iff] at hpJ; norm_num at hpJ
    · rw [h3_iff] at hpJ; norm_num at hpJ
  · ext p
    simp only [mem_hpUnion_iff, mem_fsetInsert, mem_fsetErase, hmemR]
    constructor
    · rintro ⟨J, rfl | rfl | rfl, hpJ⟩
      · exact ⟨H1, Or.inr ⟨h13, Or.inl rfl⟩, hpJ⟩
      · exact ⟨H2, Or.inr ⟨h23, Or.inr (Or.inl rfl)⟩, hpJ⟩
      · rw [h3_iff] at hpJ
        rcases le_or_gt 0 (p 0) with hx | hx
        · exact ⟨H1, Or.inr ⟨h13, Or.inl rfl⟩, (h1_iff p).mpr hx⟩
        · exact ⟨H2, Or.inr ⟨h23, Or.inr (Or.inl rfl)⟩, (h2_iff p).mpr (by linarith)⟩
    · rintro ⟨J, rfl | ⟨_, rfl | rfl | rfl⟩, hpJ⟩
      · rw [h3'_iff] at hpJ
        exact ⟨H3, Or.inr (Or.inr rfl), (h3_iff p).mpr (by linarith)⟩
      · exact ⟨H1, Or.inl rfl, hpJ⟩
      · exact ⟨H2, Or.inr (Or.inl rfl), hpJ⟩
      · exact ⟨H3, Or.inr (Or.inr rfl), hpJ⟩

/-! ### Boundary-Point Lemma and Fact 3.1 (`main.tex:465-491`) -/

/-- If `H ∈ R` is not redundant in `R` and `⋃ R ≠ ℝ²`, there is a boundary point `z ∈ ∂H` and
radius `δ > 0` avoiding all other halfplanes in `R`. -/
theorem exists_exclusive_boundary_ball {R : Finset Halfplane} {H : Halfplane}
    (hH : H ∈ R) (hnred : ¬ IsRedundant H R) (hnot : hpUnion R ≠ Set.univ) :
    ∃ (z : Point 2) (δ : ℝ), 0 < δ ∧ H.eval z = 0 ∧
      ∀ K ∈ fsetErase R H, ∀ w : Point 2,
        |w 0 - z 0| < δ → |w 1 - z 1| < δ → w ∉ K := by
  classical
  simp only [fsetErase_eq_erase]
  have hex_u : ∃ u : Point 2, u ∉ hpUnion R := by
    by_contra hall
    push Not at hall
    exact hnot (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨u, hu⟩ := hex_u
  have hu_neg : ∀ K ∈ R, K.eval u < 0 := by
    intro K hK
    by_contra hge
    push Not at hge
    exact hu (mem_hpUnion_iff.mpr ⟨K, hK, hge⟩)
  have hex_x : ∃ x : Point 2, x ∈ H ∧ x ∉ hpUnion (R.erase H) := by
    by_contra hsub
    push Not at hsub
    refine hnred ((isRedundant_iff_subset hH).mpr fun x hx ↦ ?_)
    rw [fsetErase_eq_erase]
    exact hsub x hx
  obtain ⟨x, hxH, hxNot⟩ := hex_x
  have hxH_nn : 0 ≤ H.eval x := hxH
  have hx_neg : ∀ K ∈ R.erase H, K.eval x < 0 := by
    intro K hK
    by_contra hge
    push Not at hge
    exact hxNot (mem_hpUnion_iff.mpr ⟨K, hK, hge⟩)
  have hHu : H.eval u < 0 := hu_neg H hH
  let t : ℝ := -H.eval u / (H.eval x - H.eval u)
  have hden : 0 < H.eval x - H.eval u := by linarith
  have ht_pos : 0 < t := div_pos (by linarith) hden
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hden]
    linarith
  let z : Point 2 := (1 - t) • u + t • x
  have hzH : H.eval z = 0 := by
    dsimp only [z]
    rw [Halfplane.eval_convexComb]
    have h1 : 1 - (1 - t) - t = 0 := by ring
    rw [h1, zero_mul, add_zero]
    dsimp only [t]
    field_simp
    ring
  have hz_neg : ∀ K ∈ R.erase H, K.eval z < 0 := by
    intro K hK
    dsimp only [z]
    rw [Halfplane.eval_convexComb]
    have h1 : 1 - (1 - t) - t = 0 := by ring
    rw [h1, zero_mul, add_zero]
    have hKu : K.eval u < 0 := hu_neg K (Finset.mem_of_mem_erase hK)
    have hKx : K.eval x < 0 := hx_neg K hK
    nlinarith
  by_cases hemp : (R.erase H).Nonempty
  · let δ : ℝ := (R.erase H).inf' hemp (fun K ↦ -K.eval z) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      refine div_pos ?_ (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro K hK
      linarith [hz_neg K hK]
    refine ⟨z, δ, hδ_pos, hzH, fun K hK w hw0 hw1 hwK ↦ ?_⟩
    have hle : 2 * δ ≤ -K.eval z := by
      have h1 : (R.erase H).inf' hemp (fun J : Halfplane ↦ -J.eval z) ≤ -K.eval z :=
        Finset.inf'_le (f := fun J : Halfplane ↦ -J.eval z) hK
      have h2 : 2 * δ = (R.erase H).inf' hemp (fun J : Halfplane ↦ -J.eval z) := by
        dsimp only [δ]; ring
      linarith
    have hdiff : K.eval w - K.eval z ≤ |w 0 - z 0| + |w 1 - z 1| := by
      have h1 : K.eval w - K.eval z = K.a * (w 0 - z 0) + K.b * (w 1 - z 1) := by
        simp only [Halfplane.eval_eq_linear]; ring
      rw [h1]
      have ha : K.a * (w 0 - z 0) ≤ |w 0 - z 0| := by
        calc K.a * (w 0 - z 0) ≤ |K.a * (w 0 - z 0)| := le_abs_self _
          _ = |K.a| * |w 0 - z 0| := abs_mul _ _
          _ ≤ 1 * |w 0 - z 0| := mul_le_mul_of_nonneg_right K.abs_a_le_one (abs_nonneg _)
          _ = |w 0 - z 0| := one_mul _
      have hb : K.b * (w 1 - z 1) ≤ |w 1 - z 1| := by
        calc K.b * (w 1 - z 1) ≤ |K.b * (w 1 - z 1)| := le_abs_self _
          _ = |K.b| * |w 1 - z 1| := abs_mul _ _
          _ ≤ 1 * |w 1 - z 1| := mul_le_mul_of_nonneg_right K.abs_b_le_one (abs_nonneg _)
          _ = |w 1 - z 1| := one_mul _
      linarith
    have hw_nn : 0 ≤ K.eval w := hwK
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine ⟨z, 1, zero_lt_one, hzH, fun K hK ↦ ?_⟩
    rw [hemp] at hK
    exact (Finset.notMem_empty K hK).elim

/-- Two halfplanes that agree on an open neighborhood of a boundary point `z ∈ ∂H` must be equal. -/
theorem halfplane_eq_of_local_equiv {H H' : Halfplane} {z : Point 2} {δ : ℝ}
    (hδ : 0 < δ) (hz : H.eval z = 0)
    (heq : ∀ w : Point 2, |w 0 - z 0| < δ → |w 1 - z 1| < δ → (w ∈ H ↔ w ∈ H')) :
    H' = H := by
  have hball_step : ∀ (d : Point 2) (r : ℝ), |d 0| ≤ 1 → |d 1| ≤ 1 → 0 < r → r < δ →
      (z + r • d ∈ H ↔ z + r • d ∈ H') := by
    intro d r hd0 hd1 hr hrδ
    refine heq (z + r • d) ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
        abs_mul, abs_of_pos hr]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
        abs_mul, abs_of_pos hr]
      nlinarith
  have hzH' : 0 ≤ H'.eval z :=
    (heq z (by simp [hδ]) (by simp [hδ])).mp (by rw [Halfplane.mem_iff_eval, hz])
  have hzH'_le : H'.eval z ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdot_le : |dot2 H'.normal H.normal| ≤ 2 := by
      have ha : |H'.a * H.a| ≤ 1 := by
        rw [abs_mul]
        nlinarith [H'.abs_a_le_one, H.abs_a_le_one, abs_nonneg H'.a, abs_nonneg H.a]
      have hb : |H'.b * H.b| ≤ 1 := by
        rw [abs_mul]
        nlinarith [H'.abs_b_le_one, H.abs_b_le_one, abs_nonneg H'.b, abs_nonneg H.b]
      simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
      exact (abs_add_le _ _).trans (by linarith)
    let r' : ℝ := min (δ / 2) (H'.eval z / 4)
    have hr'_pos : 0 < r' := lt_min (by linarith) (by linarith)
    have hr'_lt : r' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hneg_n : |(-H.normal) 0| ≤ 1 ∧ |(-H.normal) 1| ≤ 1 := by
      simp only [PiLp.neg_apply, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one, abs_neg]
      exact ⟨H.abs_a_le_one, H.abs_b_le_one⟩
    have hiff := hball_step (-H.normal) r' hneg_n.1 hneg_n.2 hr'_pos hr'_lt
    have hnotH : z + r' • (-H.normal) ∉ H := by
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz, zero_add]
      have hdot : dot2 H.normal (-H.normal) = -1 := by
        simp only [dot2_eq_coords, PiLp.neg_apply, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
        linarith [H.norm_sq]
      rw [hdot]; linarith
    have hinH' : z + r' • (-H.normal) ∈ H' := by
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec]
      have hdot : dot2 H'.normal (-H.normal) = -dot2 H'.normal H.normal := by
        simp only [dot2_eq_coords, PiLp.neg_apply]; ring
      rw [hdot]
      have h1 : dot2 H'.normal H.normal ≤ 2 := (le_abs_self _).trans hdot_le
      have h2 : r' ≤ H'.eval z / 4 := min_le_right _ _
      nlinarith
    exact hnotH (hiff.mpr hinH')
  have hzH'_eq : H'.eval z = 0 := le_antisymm hzH'_le hzH'
  -- Test tangent directions `± H.tangent` and inward normal `+ H.normal`.
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hr_lt : r < δ := half_lt_self hδ
  have ht_pos_in : z + r • H.tangent ∈ H := by
    rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz]
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2, mkPt2_zero,
      mkPt2_one]
    linarith
  have ht_neg_in : z + r • (-H.tangent) ∈ H := by
    rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz]
    simp only [dot2_eq_coords, PiLp.neg_apply, Halfplane.normal_eq_mkPt2,
      Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
    linarith
  have ht_bd : |H.tangent 0| ≤ 1 ∧ |H.tangent 1| ≤ 1 := by
    simp [Halfplane.tangent_eq_mkPt2, H.abs_a_le_one, H.abs_b_le_one]
  have ht_neg_bd : |(-H.tangent) 0| ≤ 1 ∧ |(-H.tangent) 1| ≤ 1 := by
    simp [Halfplane.tangent_eq_mkPt2, H.abs_a_le_one, H.abs_b_le_one]
  have h1 : 0 ≤ H'.eval (z + r • H.tangent) :=
    (hball_step H.tangent r ht_bd.1 ht_bd.2 hr_pos hr_lt).mp ht_pos_in
  have h2 : 0 ≤ H'.eval (z + r • (-H.tangent)) :=
    (hball_step (-H.tangent) r ht_neg_bd.1 ht_neg_bd.2 hr_pos hr_lt).mp ht_neg_in
  rw [Halfplane.eval_add_smul_vec, hzH'_eq, zero_add] at h1 h2
  have hdot_t0 : dot2 H'.normal H.tangent = 0 := by
    have hneg : dot2 H'.normal (-H.tangent) = -dot2 H'.normal H.tangent := by
      simp [dot2_eq_coords]; ring
    rw [hneg] at h2
    nlinarith
  have hn_in : z + r • H.normal ∈ H := by
    rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz, zero_add]
    have hdot : dot2 H.normal H.normal = 1 := by
      simp [dot2_eq_coords, Halfplane.normal_eq_mkPt2]; linarith [H.norm_sq]
    rw [hdot]; linarith
  have hn_bd : |H.normal 0| ≤ 1 ∧ |H.normal 1| ≤ 1 := by
    simp [Halfplane.normal_eq_mkPt2, H.abs_a_le_one, H.abs_b_le_one]
  have h3 : 0 ≤ H'.eval (z + r • H.normal) :=
    (hball_step H.normal r hn_bd.1 hn_bd.2 hr_pos hr_lt).mp hn_in
  rw [Halfplane.eval_add_smul_vec, hzH'_eq, zero_add] at h3
  have hdot_n_nn : 0 ≤ dot2 H'.normal H.normal := by nlinarith
  have hdet0 : det2 H.normal H'.normal = 0 := by
    simp only [det2_eq_coords, dot2_eq_coords, Halfplane.normal_eq_mkPt2,
      Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one] at hdot_t0 ⊢
    linarith
  have hdot_sq : (dot2 H'.normal H.normal) ^ 2 = 1 := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    simp only [det2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one] at hdet0
    nlinarith [H.norm_sq, H'.norm_sq]
  have hdot_n_pos : 0 < dot2 H'.normal H.normal := by nlinarith
  have hdot_comm : dot2 H.normal H'.normal = dot2 H'.normal H.normal := by
    simp [dot2_eq_coords]; ring
  have hang0 : hpAngle H H' = 0 := by
    rw [hpAngle_eq_cwAngle]
    rw [cwAngle_eq_zero_iff H.normal_ne_zero H'.normal_ne_zero]
    exact ⟨hdet0, by linarith⟩
  obtain ⟨ha, hb⟩ := (hpAngle_eq_zero_iff_normal_eq H H').mp hang0
  have hc : H'.c = H.c := by
    simp only [Halfplane.eval_eq_linear] at hz hzH'_eq
    rw [← ha, ← hb] at hzH'_eq
    linarith
  exact Halfplane.ext ha.symm hb.symm hc

/-- **Fact 3.1(i) (`main.tex:469`)**: In an irreducible family `R` with `⋃ R ≠ ℝ²`, replacing any
`H ∈ R` by a different halfplane `H' ≠ H` strictly changes the union. -/
theorem fact_2propR_i {R : Finset Halfplane} (hirr : IsIrreducible R)
    (hnot : hpUnion R ≠ Set.univ) {H H' : Halfplane} (hHR : H ∈ R) (hne : H' ≠ H) :
    hpUnion R ≠ hpUnion (fsetInsert H' (fsetErase R H)) := by
  classical
  rw [fsetErase_eq_erase, fsetInsert_eq_insert]
  intro heq
  obtain ⟨z, δ, hδ, hzH, havoid⟩ := exists_exclusive_boundary_ball hHR (hirr H hHR) hnot
  have havoid' : ∀ K ∈ R.erase H, ∀ w : Point 2,
      |w 0 - z 0| < δ → |w 1 - z 1| < δ → w ∉ K := by
    simpa [fsetErase_eq_erase] using havoid
  have hloc : ∀ w : Point 2, |w 0 - z 0| < δ → |w 1 - z 1| < δ → (w ∈ H ↔ w ∈ H') := by
    intro w hw0 hw1
    have hiff : w ∈ hpUnion R ↔ w ∈ hpUnion (insert H' (R.erase H)) := by rw [heq]
    constructor
    · intro hwH
      have hwR' : w ∈ hpUnion (insert H' (R.erase H)) :=
        hiff.mp (mem_hpUnion_iff.mpr ⟨H, hHR, hwH⟩)
      obtain ⟨K, hK, hwK⟩ := mem_hpUnion_iff.mp hwR'
      rcases Finset.mem_insert.mp hK with rfl | hKe
      · exact hwK
      · exact (havoid' K hKe w hw0 hw1 hwK).elim
    · intro hwH'
      have hwR : w ∈ hpUnion R :=
        hiff.mpr (mem_hpUnion_iff.mpr ⟨H', Finset.mem_insert_self .., hwH'⟩)
      obtain ⟨K, hK, hwK⟩ := mem_hpUnion_iff.mp hwR
      by_cases hKH : K = H
      · rwa [← hKH]
      · exact (havoid' K (Finset.mem_erase.mpr ⟨hKH, hK⟩) w hw0 hw1 hwK).elim
  exact hne (halfplane_eq_of_local_equiv hδ hzH hloc)

/-- **Fact 3.1(ii) (`main.tex:470`)**: If `R` is irreducible, `⋃ R ≠ ℝ²`, and `⋂ R ≠ ∅`, then `R`
can be ordered as `H₁, ..., Hₜ` with `0 < ang(H₁, H₂) < ... < ang(H₁, Hₜ) < π`. -/
theorem fact_2propR_ii {R : Finset Halfplane} (hirr : IsIrreducible R)
    (hnot : hpUnion R ≠ Set.univ) (hinter : (hpInter R).Nonempty) :
    ∃ (L : List Halfplane), L.Nodup ∧ toFset L = R ∧
      (∀ (i : Fin L.length) (hi : (0 : ℕ) < i.1),
        (0 : ℝ) < hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] ∧
        hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] < Real.pi) ∧
      (∀ (i j : Fin L.length) (hi : (0 : ℕ) < i.1), i.1 < j.1 →
        hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] <
        hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[j]) := by
  classical
  by_cases hemp : R = ∅
  · subst hemp
    refine ⟨[], List.nodup_nil, by simp, fun i _ ↦ Fin.elim0 i, fun i _ _ _ ↦ Fin.elim0 i⟩
  · obtain ⟨p, hp⟩ := hinter
    have hex_q : ∃ q : Point 2, q ∉ hpUnion R := by
      by_contra hall; push Not at hall
      exact hnot (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨q, hq⟩ := hex_q
    let d : Point 2 := p - q
    let dPerp : Point 2 := mkPt2 (-d 1) (d 0)
    have hdot_pos : ∀ H ∈ R, 0 < dot2 H.normal d := by
      intro H hHR
      have hpH : 0 ≤ H.eval p := mem_hpInter_iff.mp hp H hHR
      have hqH : H.eval q < 0 := by
        by_contra hge; push Not at hge
        exact hq (mem_hpUnion_iff.mpr ⟨H, hHR, hge⟩)
      have hdiff : dot2 H.normal d = H.eval p - H.eval q := by
        simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.eval_eq_linear, d,
          PiLp.sub_apply,
          mkPt2_zero, mkPt2_one]
        ring
      linarith
    have hd_ne : d ≠ 0 := by
      obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      intro h0
      have h1 := hdot_pos H₀ hH₀
      rw [h0] at h1
      simp [dot2_eq_coords] at h1
    have hdPerp_ne : dPerp ≠ 0 := by
      intro h0
      apply hd_ne
      refine pt2_ext ?_ ?_
      · have := congrArg (fun v : Point 2 ↦ v 1) h0; simpa [dPerp] using this
      · have := congrArg (fun v : Point 2 ↦ v 0) h0; simpa [dPerp] using this
    have hang_in : ∀ H ∈ R, 0 < cwAngle dPerp H.normal ∧ cwAngle dPerp H.normal < Real.pi := by
      intro H hHR
      rw [cwAngle_pos_and_lt_pi_iff hdPerp_ne H.normal_ne_zero]
      have hdet : det2 dPerp H.normal = -dot2 H.normal d := by
        simp only [det2_eq_coords, dot2_eq_coords, dPerp, Halfplane.normal_eq_mkPt2, mkPt2_zero,
          mkPt2_one]
        ring
      linarith [hdot_pos H hHR]
    let key : Halfplane → ℝ := fun H ↦ cwAngle dPerp H.normal
    let L : List Halfplane := (timeSortByKey key R.toList).ret
    have hperm : L.Perm R.toList := timeSortByKey_perm key R.toList
    have hnd : L.Nodup := hperm.nodup_iff.mpr R.nodup_toList
    have hfin : toFset L = R := by
      ext H
      simp only [mem_toFset, hperm.mem_iff, Finset.mem_toList]
    have hmemR : ∀ k : Fin L.length, L[k] ∈ R := fun k ↦ by
      have hk := List.getElem_mem k.2
      rw [← mem_toFset, hfin] at hk
      exact hk
    have hsorted : L.Pairwise (fun H J ↦ key H ≤ key J) := timeSortByKey_sorted key R.toList
    have hlt_key : ∀ (a b : Fin L.length), a.1 < b.1 → key L[a] < key L[b] := by
      intro a b hab
      have hle : key L[a] ≤ key L[b] := List.pairwise_iff_getElem.mp hsorted a.1 b.1 a.2 b.2 hab
      by_contra hnotlt
      have heq : key L[a] = key L[b] := le_antisymm hle (le_of_not_gt hnotlt)
      have hne : L[a] ≠ L[b] := fun h ↦ by
        have := (List.nodup_iff_injective_getElem.mp hnd) h
        omega
      have haR : L[a] ∈ R := hmemR a
      have hbR : L[b] ∈ R := hmemR b
      have hang0 : hpAngle L[a] L[b] = 0 :=
        cwAngle_eq_zero_of_cwAngle_eq hdPerp_ne L[a].normal_ne_zero L[b].normal_ne_zero heq
      rcases hp_subset_or_subset_of_hpAngle_zero hang0 with hsub | hsub
      · refine hirr L[a] haR ((isRedundant_iff_subset haR).mpr fun x hx ↦ ?_)
        rw [fsetErase_eq_erase]
        exact mem_hpUnion_iff.mpr ⟨L[b], Finset.mem_erase.mpr ⟨hne.symm, hbR⟩, hsub hx⟩
      · refine hirr L[b] hbR ((isRedundant_iff_subset hbR).mpr fun x hx ↦ ?_)
        rw [fsetErase_eq_erase]
        exact mem_hpUnion_iff.mpr ⟨L[a], Finset.mem_erase.mpr ⟨hne, haR⟩, hsub hx⟩
    refine ⟨L, hnd, hfin, fun i hi ↦ ?_, fun i j hi hij ↦ ?_⟩
    · have h0len : 0 < L.length := Nat.lt_trans hi i.2
      let i0 : Fin L.length := ⟨0, h0len⟩
      have h0R : L[i0] ∈ R := hmemR i0
      have hiR : L[i] ∈ R := hmemR i
      have hki := hlt_key i0 i (by simpa [i0] using hi)
      have hadd_i := cwAngle_add_of_lt hdPerp_ne L[i0].normal_ne_zero L[i].normal_ne_zero hki
      have hpi_i := (hang_in L[i] hiR).2
      have hpos_0 := (hang_in L[i0] h0R).1
      have hget0 : L[i0] = L[0]'h0len := rfl
      rw [hget0] at hadd_i hpos_0
      simp only [hpAngle_eq_cwAngle]
      exact ⟨by simpa using hadd_i.2, by linarith [hadd_i.1, hpi_i, hpos_0]⟩
    · have h0len : 0 < L.length := Nat.lt_trans hi i.2
      let i0 : Fin L.length := ⟨0, h0len⟩
      have hki := hlt_key i0 i (by simpa [i0] using hi)
      have hkj := hlt_key i0 j (by simp only [i0]; omega)
      have hkij := hlt_key i j hij
      have hadd_i := cwAngle_add_of_lt hdPerp_ne L[i0].normal_ne_zero L[i].normal_ne_zero hki
      have hadd_j := cwAngle_add_of_lt hdPerp_ne L[i0].normal_ne_zero L[j].normal_ne_zero hkj
      have hget0 : L[i0] = L[0]'h0len := rfl
      rw [hget0] at hadd_i hadd_j
      dsimp only [key] at hkij
      simp only [hpAngle_eq_cwAngle]
      linarith [hadd_i.1, hadd_j.1, hkij]

/-- **Fact 3.1 (`\label{fact-2propR}`, `main.tex:465-491`)**: Combined statement of (i) and (ii). -/
theorem fact_2propR {R : Finset Halfplane} (hirr : IsIrreducible R) (hnot : hpUnion R ≠ Set.univ) :
    (∀ H ∈ R, ∀ H' : Halfplane, H' ≠ H →
      hpUnion R ≠ hpUnion (fsetInsert H' (fsetErase R H))) ∧
    ((hpInter R).Nonempty →
      ∃ (L : List Halfplane), L.Nodup ∧ toFset L = R ∧
        (∀ (i : Fin L.length) (hi : (0 : ℕ) < i.1),
          (0 : ℝ) < hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] ∧
          hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] < Real.pi) ∧
        (∀ (i j : Fin L.length) (hi : (0 : ℕ) < i.1), i.1 < j.1 →
          hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[i] <
          hpAngle (L[0]'(Nat.lt_trans hi i.2)) L[j])) :=
  ⟨fun _ hH _ hne ↦ fact_2propR_i hirr hnot hH hne, fun h ↦ fact_2propR_ii hirr hnot h⟩

/-! ### Fact 3.2 (`main.tex:493-533`) -/

/-- **Fact 3.2(i) (`main.tex:500`)**: If `0 < ang(H₁, H₂) < ... < ang(H₁, Hₜ) ≤ π` and
`H₁ ∪ Hₜ ≠ ℝ²`, then neither `H₁` nor `Hₜ` is redundant in `{H₁, ..., Hₜ}`. -/
theorem fact_2propH_i {t : ℕ} (ht : 2 ≤ t) (H : Fin t → Halfplane)
    (hinc : ∀ i j : Fin t, 0 < i.1 → i.1 < j.1 →
      0 < hpAngle (H ⟨0, by omega⟩) (H i) ∧
      hpAngle (H ⟨0, by omega⟩) (H i) < hpAngle (H ⟨0, by omega⟩) (H j))
    (hlast_pos : 0 < hpAngle (H ⟨0, by omega⟩) (H ⟨t - 1, by omega⟩))
    (hlast_le : hpAngle (H ⟨0, by omega⟩) (H ⟨t - 1, by omega⟩) ≤ Real.pi)
    (hnot : ((H ⟨0, by omega⟩ : Set (Point 2)) ∪
      (H ⟨t - 1, by omega⟩ : Set (Point 2))) ≠ Set.univ) :
    let R := fsetImage H Finset.univ
    ¬ IsRedundant (H ⟨0, by omega⟩) R ∧ ¬ IsRedundant (H ⟨t - 1, by omega⟩) R := by
  classical
  dsimp only
  rw [fsetImage_eq_image]
  set i0 : Fin t := ⟨0, by omega⟩
  set il : Fin t := ⟨t - 1, by omega⟩
  set R := Finset.univ.image H
  have h0R : H i0 ∈ R := Finset.mem_image_of_mem H (Finset.mem_univ i0)
  have hlR : H il ∈ R := Finset.mem_image_of_mem H (Finset.mem_univ il)
  have hall_ang : ∀ k : Fin t, 0 < k.1 →
      0 < hpAngle (H i0) (H k) ∧ hpAngle (H i0) (H k) ≤ hpAngle (H i0) (H il) := by
    intro k hk
    by_cases hkl : k.1 < t - 1
    · have h := hinc k il hk (by simpa [il] using hkl)
      exact ⟨h.1, h.2.le⟩
    · have heq : k = il := Fin.ext (by simp only [il]; omega)
      subst heq
      exact ⟨hlast_pos, le_rfl⟩
  have hmid_lt : ∀ k : Fin t, 0 < k.1 → k.1 < t - 1 →
      0 < hpAngle (H i0) (H k) ∧ hpAngle (H i0) (H k) < Real.pi := by
    intro k hk hkl
    have h := hinc k il hk (by simpa [il] using hkl)
    exact ⟨h.1, lt_of_lt_of_le h.2 hlast_le⟩
  have hc_sum_neg : hpAngle (H i0) (H il) = Real.pi → (H i0).c + (H il).c < 0 := by
    intro hpi
    obtain ⟨ha, hb⟩ := (hpAngle_eq_pi_iff_normal_neg (H i0) (H il)).mp hpi
    by_contra hge
    push Not at hge
    apply hnot
    ext p
    simp only [Set.mem_union, SetLike.mem_coe, Halfplane.mem_iff_eval, Set.mem_univ, iff_true]
    have hsum : (H i0).eval p + (H il).eval p = (H i0).c + (H il).c := by
      simp only [Halfplane.eval_eq_linear, ha, hb]; ring
    by_contra hboth
    push Not at hboth
    linarith
  -- Part 1: show `H i0` is not redundant by walking along `z₀ + s • (H i0).tangent`.
  constructor
  · rw [isRedundant_iff_subset h0R, fsetErase_eq_erase]
    intro hsub
    let z₀ : Point 2 := (H i0).basePoint
    have hz0 : (H i0).eval z₀ = 0 := (H i0).eval_basePoint
    let d := (H i0).tangent
    have hd_dot : ∀ K : Halfplane, dot2 K.normal d = det2 (H i0).normal K.normal := by
      intro K
      simp only [dot2_eq_coords, det2_eq_coords, d, Halfplane.normal_eq_mkPt2,
        Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
      ring
    let Sbad : Finset (Fin t) := Finset.univ.filter fun k ↦
      0 < k.1 ∧ hpAngle (H i0) (H k) < Real.pi
    let s : ℝ := if hne : Sbad.Nonempty then
        Sbad.sup' hne
          (fun k ↦ (|(H k).eval z₀| + 1) / (-det2 (H i0).normal (H k).normal)) + 1
      else 1
    let p : Point 2 := z₀ + s • d
    have hp0 : p ∈ H i0 := by
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz0, hd_dot, det2_self]
      simp
    obtain ⟨K, hKe, hpK⟩ := mem_hpUnion_iff.mp (hsub hp0)
    obtain ⟨hKne, hKR⟩ := Finset.mem_erase.mp hKe
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hKR
    have hk_pos : 0 < k.1 := by
      by_contra h0
      have heq : k = i0 := Fin.ext (by simp only [i0]; omega)
      exact hKne (by rw [heq])
    rcases lt_or_eq_of_le (le_trans (hall_ang k hk_pos).2 hlast_le) with hltpi | heqpi
    · have hkS : k ∈ Sbad := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos, hltpi⟩
      have hdet : det2 (H i0).normal (H k).normal < 0 :=
        (cwAngle_pos_and_lt_pi_iff (H i0).normal_ne_zero (H k).normal_ne_zero).mp
          ⟨(hall_ang k hk_pos).1, hltpi⟩
      have hs_ge : (|(H k).eval z₀| + 1) / (-det2 (H i0).normal (H k).normal) < s := by
        dsimp only [s]
        have hne : Sbad.Nonempty := ⟨k, hkS⟩
        simp only [hne, ↓reduceDIte]
        have hle := Finset.le_sup' (f := fun j ↦ (|(H j).eval z₀| + 1) /
          (-det2 (H i0).normal (H j).normal)) hkS
        linarith
      have hmul : |(H k).eval z₀| + 1 < s * (-det2 (H i0).normal (H k).normal) :=
        (div_lt_iff₀ (by linarith)).mp hs_ge
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hd_dot] at hpK
      linarith [le_abs_self ((H k).eval z₀)]
    · have hkl : k = il := by
        by_contra hne
        have hkl' : k.1 < t - 1 := by
          have : k.1 ≠ t - 1 := fun h ↦ hne (Fin.ext (by simpa [il] using h))
          omega
        have hlt := (hmid_lt k hk_pos hkl').2
        linarith
      subst hkl
      have hneg := hc_sum_neg heqpi
      obtain ⟨ha, hb⟩ := (hpAngle_eq_pi_iff_normal_neg (H i0) (H il)).mp heqpi
      have hp0_eq : (H i0).eval p = 0 := by
        rw [Halfplane.eval_add_smul_vec, hz0, hd_dot, det2_self]; simp
      have hsum : (H i0).eval p + (H il).eval p = (H i0).c + (H il).c := by
        simp only [Halfplane.eval_eq_linear, ha, hb]; ring
      have hpK' : 0 ≤ (H il).eval p := hpK
      linarith
  -- Part 2: symmetric ray argument for `H il` along `-(H il).tangent`.
  · rw [isRedundant_iff_subset hlR, fsetErase_eq_erase]
    intro hsub
    let z₀ : Point 2 := (H il).basePoint
    have hz0 : (H il).eval z₀ = 0 := (H il).eval_basePoint
    let d := -(H il).tangent
    have hd_dot : ∀ K : Halfplane, dot2 K.normal d = det2 K.normal (H il).normal := by
      intro K
      simp only [dot2_eq_coords, det2_eq_coords, d, PiLp.neg_apply, Halfplane.normal_eq_mkPt2,
        Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]
      ring
    have hang_kl : ∀ k : Fin t, k.1 < t - 1 →
        0 < hpAngle (H k) (H il) ∧ hpAngle (H k) (H il) ≤ Real.pi := by
      intro k hkl
      by_cases hk0 : k.1 = 0
      · have heq : k = i0 := Fin.ext (by simpa [i0] using hk0)
        subst heq; exact ⟨hlast_pos, hlast_le⟩
      · have hkpos : 0 < k.1 := by omega
        have hinc_k := hinc k il hkpos (by simpa [il] using hkl)
        have hadd := cwAngle_add_of_lt (H i0).normal_ne_zero (H k).normal_ne_zero
          (H il).normal_ne_zero hinc_k.2
        simp only [hpAngle_eq_cwAngle] at hinc_k hlast_le ⊢
        exact ⟨hadd.2, by linarith [hadd.1, hinc_k.1, hlast_le]⟩
    let Sbad : Finset (Fin t) := Finset.univ.filter fun k ↦
      k.1 < t - 1 ∧ hpAngle (H k) (H il) < Real.pi
    let s : ℝ := if hne : Sbad.Nonempty then
        Sbad.sup' hne
          (fun k ↦ (|(H k).eval z₀| + 1) / (-det2 (H k).normal (H il).normal)) + 1
      else 1
    let p : Point 2 := z₀ + s • d
    have hpl : p ∈ H il := by
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hz0, hd_dot, det2_self]
      simp
    obtain ⟨K, hKe, hpK⟩ := mem_hpUnion_iff.mp (hsub hpl)
    obtain ⟨hKne, hKR⟩ := Finset.mem_erase.mp hKe
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hKR
    have hkl : k.1 < t - 1 := by
      by_contra hge
      have heq : k = il := Fin.ext (by simp only [il]; omega)
      exact hKne (by rw [heq])
    rcases lt_or_eq_of_le (hang_kl k hkl).2 with hltpi | heqpi
    · have hkS : k ∈ Sbad := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkl, hltpi⟩
      have hdet : det2 (H k).normal (H il).normal < 0 :=
        (cwAngle_pos_and_lt_pi_iff (H k).normal_ne_zero (H il).normal_ne_zero).mp
          ⟨(hang_kl k hkl).1, hltpi⟩
      have hs_ge : (|(H k).eval z₀| + 1) / (-det2 (H k).normal (H il).normal) < s := by
        dsimp only [s]
        have hne : Sbad.Nonempty := ⟨k, hkS⟩
        simp only [hne, ↓reduceDIte]
        have hle := Finset.le_sup' (f := fun j ↦ (|(H j).eval z₀| + 1) /
          (-det2 (H j).normal (H il).normal)) hkS
        linarith
      have hmul : |(H k).eval z₀| + 1 < s * (-det2 (H k).normal (H il).normal) :=
        (div_lt_iff₀ (by linarith)).mp hs_ge
      rw [Halfplane.mem_iff_eval, Halfplane.eval_add_smul_vec, hd_dot] at hpK
      linarith [le_abs_self ((H k).eval z₀)]
    · have hk0 : k = i0 := by
        by_contra hne
        have hkpos : 0 < k.1 := by
          have : k.1 ≠ 0 := fun h0 ↦ hne (Fin.ext (by simpa [i0] using h0))
          omega
        have hinc_k := hinc k il hkpos (by simpa [il] using hkl)
        have hadd := cwAngle_add_of_lt (H i0).normal_ne_zero (H k).normal_ne_zero
          (H il).normal_ne_zero hinc_k.2
        simp only [hpAngle_eq_cwAngle] at hinc_k hlast_le heqpi
        linarith [hadd.1, hinc_k.1, hlast_le, heqpi]
      subst hk0
      have hneg := hc_sum_neg heqpi
      obtain ⟨ha, hb⟩ := (hpAngle_eq_pi_iff_normal_neg (H i0) (H il)).mp heqpi
      have hpl_eq : (H il).eval p = 0 := by
        rw [Halfplane.eval_add_smul_vec, hz0, hd_dot, det2_self]; simp
      have hsum : (H i0).eval p + (H il).eval p = (H i0).c + (H il).c := by
        simp only [Halfplane.eval_eq_linear, ha, hb]; ring
      have hpK' : 0 ≤ (H i0).eval p := hpK
      linarith

/-- **Fact 3.2(ii) (`main.tex:501`)**: If `0 < ang(H₁, H₂) < ... < ang(H₁, Hₜ) ≤ π` and
`{H₁, ..., Hₜ}` is irreducible, then `⋂_{i=1}^t Hᵢ = H₁ ∩ Hₜ`. -/
theorem fact_2propH_ii {t : ℕ} (ht : 2 ≤ t) (H : Fin t → Halfplane)
    (hinc : ∀ i j : Fin t, 0 < i.1 → i.1 < j.1 →
      0 < hpAngle (H ⟨0, by omega⟩) (H i) ∧
      hpAngle (H ⟨0, by omega⟩) (H i) < hpAngle (H ⟨0, by omega⟩) (H j))
    (hlast_le : hpAngle (H ⟨0, by omega⟩) (H ⟨t - 1, by omega⟩) ≤ Real.pi)
    (hirr : IsIrreducible (fsetImage H Finset.univ)) :
    hpInter (fsetImage H Finset.univ) =
      (H ⟨0, by omega⟩ : Set (Point 2)) ∩ (H ⟨t - 1, by omega⟩ : Set (Point 2)) := by
  classical
  rw [fsetImage_eq_image] at hirr ⊢
  set i0 : Fin t := ⟨0, by omega⟩
  set il : Fin t := ⟨t - 1, by omega⟩
  set R := Finset.univ.image H
  ext p
  simp only [mem_hpInter_iff, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · intro hall
    exact ⟨hall (H i0) (Finset.mem_image_of_mem H (Finset.mem_univ i0)),
           hall (H il) (Finset.mem_image_of_mem H (Finset.mem_univ il))⟩
  · rintro ⟨hp0, hpl⟩ K hKR
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hKR
    by_cases hk0 : k = i0
    · rwa [hk0]
    by_cases hkl : k = il
    · rwa [hkl]
    have hk_pos : 0 < k.1 := by
      have : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext (by simpa [i0] using h))
      omega
    have hk_lt : k.1 < t - 1 := by
      have : k.1 ≠ t - 1 := fun h ↦ hkl (Fin.ext (by simpa [il] using h))
      omega
    have hinc_k := hinc k il hk_pos (by simpa [il] using hk_lt)
    have hkR : H k ∈ R := Finset.mem_image_of_mem H (Finset.mem_univ k)
    have hne0 : H i0 ≠ H k := fun heq ↦ by
      have h0 : hpAngle (H i0) (H k) = 0 := by
        rw [← heq]; exact cwAngle_self (H i0).normal_ne_zero
      linarith [hinc_k.1]
    have hnel : H il ≠ H k := fun heq ↦ by
      rw [heq] at hinc_k
      linarith [hinc_k.2]
    rcases eq_or_lt_of_le hlast_le with hpi | hltpi
    · obtain ⟨ha, hb⟩ := (hpAngle_eq_pi_iff_normal_neg (H i0) (H il)).mp hpi
      have hsum : ∀ x : Point 2,
          (H i0).eval x + (H il).eval x = (H i0).c + (H il).c := fun x ↦ by
        simp only [Halfplane.eval_eq_linear, ha, hb]; ring
      rcases lt_or_ge ((H i0).c + (H il).c) 0 with hneg | hnn
      · have hp0' : 0 ≤ (H i0).eval p := hp0
        have hpl' : 0 ≤ (H il).eval p := hpl
        linarith [hsum p]
      · exfalso
        refine hirr (H k) hkR ((isRedundant_iff_subset hkR).mpr fun x _ ↦ ?_)
        rw [fsetErase_eq_erase]
        rcases le_or_gt 0 ((H i0).eval x) with hx0 | hx0
        · exact mem_hpUnion_iff.mpr ⟨H i0, Finset.mem_erase.mpr
            ⟨hne0, Finset.mem_image_of_mem H (Finset.mem_univ i0)⟩,
            Halfplane.mem_iff_eval.mpr hx0⟩
        · exact mem_hpUnion_iff.mpr ⟨H il, Finset.mem_erase.mpr
            ⟨hnel, Finset.mem_image_of_mem H (Finset.mem_univ il)⟩,
            Halfplane.mem_iff_eval.mpr (by linarith [hsum x])⟩
    · obtain ⟨α, β, hα, hβ, hcomb⟩ := pos_comb_of_cwAngle_between
        (H i0).normal_ne_zero (H k).normal_ne_zero (H il).normal_ne_zero
        hinc_k.1 hinc_k.2 hltpi
      have ha_comb : (H k).a = α * (H i0).a + β * (H il).a := by
        have := congrArg (fun v : Point 2 ↦ v 0) hcomb
        simpa [Halfplane.normal_eq_mkPt2] using this
      have hb_comb : (H k).b = α * (H i0).b + β * (H il).b := by
        have := congrArg (fun v : Point 2 ↦ v 1) hcomb
        simpa [Halfplane.normal_eq_mkPt2] using this
      have hc_ge : α * (H i0).c + β * (H il).c ≤ (H k).c := by
        by_contra hlt
        push Not at hlt
        refine hirr (H k) hkR ((isRedundant_iff_subset hkR).mpr fun x hx ↦ ?_)
        rw [fsetErase_eq_erase]
        have hxk : 0 ≤ (H k).eval x := hx
        have hcomb_eval : (H k).eval x - (α * (H i0).eval x + β * (H il).eval x) =
            (H k).c - (α * (H i0).c + β * (H il).c) := by
          simp only [Halfplane.eval_eq_linear, ha_comb, hb_comb]; ring
        have hpos : 0 < α * (H i0).eval x + β * (H il).eval x := by linarith
        by_cases hx0 : 0 ≤ (H i0).eval x
        · exact mem_hpUnion_iff.mpr ⟨H i0, Finset.mem_erase.mpr
            ⟨hne0, Finset.mem_image_of_mem H (Finset.mem_univ i0)⟩,
            Halfplane.mem_iff_eval.mpr hx0⟩
        · have hxl : 0 ≤ (H il).eval x := by nlinarith
          exact mem_hpUnion_iff.mpr ⟨H il, Finset.mem_erase.mpr
            ⟨hnel, Finset.mem_image_of_mem H (Finset.mem_univ il)⟩,
            Halfplane.mem_iff_eval.mpr hxl⟩
      have hcomb_p : (H k).eval p =
          α * (H i0).eval p + β * (H il).eval p +
            ((H k).c - (α * (H i0).c + β * (H il).c)) := by
        simp only [Halfplane.eval_eq_linear, ha_comb, hb_comb]; ring
      rw [Halfplane.mem_iff_eval, hcomb_p]
      have hp0' : 0 ≤ (H i0).eval p := hp0
      have hpl' : 0 ≤ (H il).eval p := hpl
      nlinarith

/-- **Fact 3.2 (`\label{fact-2propH}`, `main.tex:493-533`)**: Combined statement of (i) and (ii). -/
theorem fact_2propH {t : ℕ} (ht : 2 ≤ t) (H : Fin t → Halfplane)
    (hinc : ∀ i j : Fin t, 0 < i.1 → i.1 < j.1 →
      0 < hpAngle (H ⟨0, by omega⟩) (H i) ∧
      hpAngle (H ⟨0, by omega⟩) (H i) < hpAngle (H ⟨0, by omega⟩) (H j))
    (hlast_pos : 0 < hpAngle (H ⟨0, by omega⟩) (H ⟨t - 1, by omega⟩))
    (hlast_le : hpAngle (H ⟨0, by omega⟩) (H ⟨t - 1, by omega⟩) ≤ Real.pi) :
    (((H ⟨0, by omega⟩ : Set (Point 2)) ∪
      (H ⟨t - 1, by omega⟩ : Set (Point 2))) ≠ Set.univ →
      let R := fsetImage H Finset.univ
      ¬ IsRedundant (H ⟨0, by omega⟩) R ∧ ¬ IsRedundant (H ⟨t - 1, by omega⟩) R) ∧
    (IsIrreducible (fsetImage H Finset.univ) →
      hpInter (fsetImage H Finset.univ) =
        (H ⟨0, by omega⟩ : Set (Point 2)) ∩ (H ⟨t - 1, by omega⟩ : Set (Point 2))) :=
  ⟨fun hnot ↦ fact_2propH_i ht H hinc hlast_pos hlast_le hnot,
   fun hirr ↦ fact_2propH_ii ht H hinc hlast_le hirr⟩

end Papers.arxiv_2305_03985
