module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valérie Berthé, Karma Dajani, Charlene
   Kalle, Ela Krawczyk, Hamide Suluyer (H. Kuru), Andrea Thevis, "Rational approximations,
   multidimensional continued fractions and lattice reduction", arXiv:2303.07777,
   https://arxiv.org/abs/2303.07777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07777.Defs
import Papers.arxiv_2303_07777.NIJPBasic

/-!
# Markov Partition for the 2D Nearest Integer Jacobi–Perron Map

Formalization of the 20-atom Markov partition for the 2-dimensional nearest integer Jacobi–Perron
(NIJP) map `T_0` (Section 7.1, Theorem 7.1, and Table 1 of Berthé–Dajani–Kalle–Krawczyk–Kuru–Thevis,
arXiv:2303.07777), proved under standard Lean axioms:
- Explicit boundary image computations for `C_{2, 0, H_1}`.
- Complete first-quadrant transition table `table1ImageSet` covering all 15 cylinder-atom types
  together with `volume_symmDiff_nijpMap2_Q1_eq_zero` and named type corollaries (including full
  type-15 cylinders).
- Main Markov partition theorem `nijp_markov_partition : IsNIJPMarkovPartition markovAtomSet`.
- Allowed-digit transition corollaries following `(2, 0)` in the first quadrant and `(3, 2)`.
-/

namespace Papers.arxiv_2303_07777

public section

open MeasureTheory Set

/-! ### 1. Explicit boundary images for `C_{2, 0, H_1}` -/

/-- Image of the bottom boundary `∂₁ = {(x₁, 0) | 2/5 < x₁ < 1/2}` of `C_{2, 0, H_1}` under the
2D NIJP map `T_0` is `{(0, v) | 0 < v < 1/2}`. -/
theorem nijpMap2_C20H1_bdry1 :
    nijpMap2 '' {p : ℝ × ℝ | p.2 = 0 ∧ p.1 ∈ Ioo (2 / 5 : ℝ) (1 / 2)} =
      {q : ℝ × ℝ | q.1 = 0 ∧ q.2 ∈ Ioo (0 : ℝ) (1 / 2)} := by
  ext ⟨u, v⟩; simp only [mem_image, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hy, hx1, hx2⟩, hq⟩; dsimp only at hy hx1 hx2; subst hy
    have hx0 : 0 < x := by linarith
    have hinv1 : 2 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
    have hinv2 : 1 / x < 5 / 2 := by rw [div_lt_iff₀ hx0]; linarith
    have ha : nearestInt (1 / x) = 2 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
    have hb : nearestInt 0 = 0 := by rw [nearestInt_eq_iff]; norm_num
    have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq
    simp only [nijpMap2_fst, nijpMap2_snd, zero_div, ha, hb, Int.cast_zero, Int.cast_ofNat] at h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, hv1, hv2⟩
    refine ⟨(1 / (2 + v), 0), ⟨rfl, ?_, ?_⟩, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    · have ha : nearestInt (2 + v) = 2 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
      have hb : nearestInt 0 = 0 := by rw [nearestInt_eq_iff]; norm_num
      ext
      · rw [nijpMap2_fst]; simp [hb]
      · rw [nijpMap2_snd, one_div_one_div, ha]; norm_num

/-- Image of the vertical boundary `∂₂ = {(2/5, x₂) | 0 < x₂ < 1/5}` of `C_{2, 0, H_1}` under the
continuous branch formula `(x₂ / x₁, 1 / x₁ - 2)` of `T_0` on `C_{2, 0, H_1}` is
`{(u, 1/2) | 0 < u < 1/2}`. (At `x₁ = 2/5`, `1 / x₁ = 5/2` lies on the rounding discontinuity
where `nearestInt (5/2) = 3`.) -/
theorem nijpMap2_C20H1_bdry2 :
    (fun p : ℝ × ℝ => (p.2 / p.1, 1 / p.1 - 2)) ''
        {p : ℝ × ℝ | p.1 = 2 / 5 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 5)} =
      {q : ℝ × ℝ | q.2 = 1 / 2 ∧ q.1 ∈ Ioo (0 : ℝ) (1 / 2)} := by
  ext ⟨u, v⟩; simp only [mem_image, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, hq⟩; dsimp only at hx hy1 hy2; subst hx
    have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq; dsimp only at h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, hu1, hu2⟩
    refine ⟨(2 / 5, 2 / 5 * u), ⟨rfl, by linarith, by linarith⟩, ?_⟩
    ext <;> dsimp only <;> ring

/-- Image of the slanted boundary `∂₃ = {(x₁, 1 - 2x₁) | 2/5 < x₁ < 1/2}` of `C_{2, 0, H_1}`
under the 2D NIJP map `T_0` is `{(u, u) | 0 < u < 1/2}`. -/
theorem nijpMap2_C20H1_bdry3 :
    nijpMap2 '' {p : ℝ × ℝ | p.1 ∈ Ioo (2 / 5 : ℝ) (1 / 2) ∧ p.2 = 1 - 2 * p.1} =
      {q : ℝ × ℝ | q.2 = q.1 ∧ q.1 ∈ Ioo (0 : ℝ) (1 / 2)} := by
  ext ⟨u, v⟩; simp only [mem_image, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, hq⟩; dsimp only at hx1 hx2 hy; subst hy
    have hx0 : 0 < x := by linarith
    have hinv1 : 2 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
    have hinv2 : 1 / x < 5 / 2 := by rw [div_lt_iff₀ hx0]; linarith
    have hrat : (1 - 2 * x) / x = 1 / x - 2 := by field_simp [ne_of_gt hx0]
    have ha : nearestInt (1 / x) = 2 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
    have hb : nearestInt (1 / x - 2) = 0 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
    have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq
    simp only [nijpMap2_fst, nijpMap2_snd, hrat, ha, hb, Int.cast_zero, Int.cast_ofNat] at h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hvu, hu1, hu2⟩; subst v
    refine ⟨(1 / (2 + u), 1 - 2 * (1 / (2 + u))), ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    · have hpos : (0 : ℝ) < 1 / (2 + u) := one_div_pos.mpr (by linarith)
      have hrat : (1 - 2 * (1 / (2 + u))) / (1 / (2 + u)) = u := by
        field_simp [ne_of_gt hpos]; ring
      have ha : nearestInt (2 + u) = 2 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
      have hb : nearestInt u = 0 := (nearestInt_eq_iff _ _).mpr ⟨by linarith, by linarith⟩
      ext
      · rw [nijpMap2_fst, hrat, hb]; norm_num
      · rw [nijpMap2_snd, one_div_one_div, ha]; norm_num

/-! ### 2. First-quadrant Markov transition table -/

/-- The five Markov partition atoms lying in a given quadrant `q`. -/
def quadrantAtoms (q : Quadrant) : Finset (AtomKind × Quadrant) :=
  {(.E, q), (.F, q), (.G, q), (.H, q), (.J, q)}

lemma quadrantAtoms_def (q : Quadrant) :
    quadrantAtoms q = {(.E, q), (.F, q), (.G, q), (.H, q), (.J, q)} := by rfl

@[simp] lemma mem_quadrantAtoms {q : Quadrant} {idx : AtomKind × Quadrant} :
    idx ∈ quadrantAtoms q ↔ idx.2 = q := by
  rcases idx with ⟨k, r⟩; cases k <;> cases r <;> cases q <;> decide

/-- Explicit Finset of Markov partition atoms forming the image of
`markovAtomSet (k, .Q1) ∩ nijpCylinder2 a b` under `nijpMap2`, covering all 15 non-empty types
and the empty cases. -/
def table1ImageSet (k : AtomKind) (a b : ℤ) : Finset (AtomKind × Quadrant) :=
  match k with
  | .E =>
    if b = 2 ∧ a = 4 then {(.E, .Q1)}
    else if b = 2 ∧ a = 5 then quadrantAtoms .Q1 ∪ {(.E, .Q4), (.F, .Q4), (.H, .Q4)}
    else if b = 2 ∧ 6 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
    else if 3 ≤ b ∧ a = 2 * b - 1 then {(.G, .Q2), (.J, .Q2)}
    else if 3 ≤ b ∧ a = 2 * b then
      {(.E, .Q1)} ∪ quadrantAtoms .Q2 ∪ {(.F, .Q3), (.G, .Q3), (.H, .Q3), (.J, .Q3)}
    else if 3 ≤ b ∧ a = 2 * b + 1 then
      quadrantAtoms .Q1 ∪ quadrantAtoms .Q2 ∪ quadrantAtoms .Q3 ∪
        {(.E, .Q4), (.F, .Q4), (.H, .Q4)}
    else if 3 ≤ b ∧ 2 * b + 2 ≤ a then Finset.univ
    else ∅
  | .F =>
    if b = 1 ∧ a = 3 then {(.E, .Q1), (.F, .Q1), (.G, .Q1)}
    else if b = 1 ∧ 4 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
    else if b = 2 ∧ a = 4 then quadrantAtoms .Q2 ∪ {(.H, .Q3), (.J, .Q3)}
    else if b = 2 ∧ 5 ≤ a then quadrantAtoms .Q2 ∪ quadrantAtoms .Q3
    else ∅
  | .G =>
    if b = 1 ∧ a = 2 then {(.E, .Q1)}
    else if b = 1 ∧ a = 3 then {(.H, .Q1), (.J, .Q1), (.E, .Q4), (.F, .Q4), (.H, .Q4)}
    else if b = 2 ∧ a = 3 then {(.G, .Q2), (.J, .Q2)}
    else if b = 2 ∧ a = 4 then {(.F, .Q3), (.G, .Q3)}
    else ∅
  | .H =>
    if b = 0 ∧ a = 2 then {(.E, .Q1), (.F, .Q1), (.G, .Q1)}
    else if b = 0 ∧ 3 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
    else if b = 1 ∧ a = 3 then quadrantAtoms .Q2 ∪ {(.H, .Q3), (.J, .Q3)}
    else if b = 1 ∧ 4 ≤ a then quadrantAtoms .Q2 ∪ quadrantAtoms .Q3
    else ∅
  | .J =>
    if b = 0 ∧ a = 2 then {(.H, .Q1), (.J, .Q1)}
    else if b = 1 ∧ a = 2 then quadrantAtoms .Q2
    else if b = 1 ∧ a = 3 then {(.E, .Q3), (.F, .Q3), (.G, .Q3)}
    else ∅

lemma table1ImageSet_def (k : AtomKind) (a b : ℤ) :
    table1ImageSet k a b =
      match k with
      | .E =>
        if b = 2 ∧ a = 4 then {(.E, .Q1)}
        else if b = 2 ∧ a = 5 then quadrantAtoms .Q1 ∪ {(.E, .Q4), (.F, .Q4), (.H, .Q4)}
        else if b = 2 ∧ 6 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
        else if 3 ≤ b ∧ a = 2 * b - 1 then {(.G, .Q2), (.J, .Q2)}
        else if 3 ≤ b ∧ a = 2 * b then
          {(.E, .Q1)} ∪ quadrantAtoms .Q2 ∪ {(.F, .Q3), (.G, .Q3), (.H, .Q3), (.J, .Q3)}
        else if 3 ≤ b ∧ a = 2 * b + 1 then
          quadrantAtoms .Q1 ∪ quadrantAtoms .Q2 ∪ quadrantAtoms .Q3 ∪
            {(.E, .Q4), (.F, .Q4), (.H, .Q4)}
        else if 3 ≤ b ∧ 2 * b + 2 ≤ a then Finset.univ
        else ∅
      | .F =>
        if b = 1 ∧ a = 3 then {(.E, .Q1), (.F, .Q1), (.G, .Q1)}
        else if b = 1 ∧ 4 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
        else if b = 2 ∧ a = 4 then quadrantAtoms .Q2 ∪ {(.H, .Q3), (.J, .Q3)}
        else if b = 2 ∧ 5 ≤ a then quadrantAtoms .Q2 ∪ quadrantAtoms .Q3
        else ∅
      | .G =>
        if b = 1 ∧ a = 2 then {(.E, .Q1)}
        else if b = 1 ∧ a = 3 then {(.H, .Q1), (.J, .Q1), (.E, .Q4), (.F, .Q4), (.H, .Q4)}
        else if b = 2 ∧ a = 3 then {(.G, .Q2), (.J, .Q2)}
        else if b = 2 ∧ a = 4 then {(.F, .Q3), (.G, .Q3)}
        else ∅
      | .H =>
        if b = 0 ∧ a = 2 then {(.E, .Q1), (.F, .Q1), (.G, .Q1)}
        else if b = 0 ∧ 3 ≤ a then quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
        else if b = 1 ∧ a = 3 then quadrantAtoms .Q2 ∪ {(.H, .Q3), (.J, .Q3)}
        else if b = 1 ∧ 4 ≤ a then quadrantAtoms .Q2 ∪ quadrantAtoms .Q3
        else ∅
      | .J =>
        if b = 0 ∧ a = 2 then {(.H, .Q1), (.J, .Q1)}
        else if b = 1 ∧ a = 2 then quadrantAtoms .Q2
        else if b = 1 ∧ a = 3 then {(.E, .Q3), (.F, .Q3), (.G, .Q3)}
        else ∅ := by rfl

/-! ### 3. Linear-inequality reduction and elementary half-plane atom sets -/

/-- For `a + q.2 > 0`, membership of `nijpInv a b q` in `atomSetQ1 k` reduces to linear
inequalities in `(q.1, q.2)`. -/
private lemma mem_atomSetQ1_nijpInv_iff (k : AtomKind) {a b : ℤ} {q : ℝ × ℝ}
    (hden : 0 < (a : ℝ) + q.2) :
    nijpInv a b q ∈ atomSetQ1 k ↔
      match k with
      | .E => 2 < (b : ℝ) + q.1 ∧ 2 * ((b : ℝ) + q.1) < (a : ℝ) + q.2
      | .F => 1 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 2 ∧ (b : ℝ) + q.1 + 2 < (a : ℝ) + q.2
      | .G => 1 < (b : ℝ) + q.1 ∧ 2 * ((b : ℝ) + q.1) < (a : ℝ) + q.2 ∧
                (a : ℝ) + q.2 < (b : ℝ) + q.1 + 2
      | .H => 0 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 1 ∧ (b : ℝ) + q.1 + 2 < (a : ℝ) + q.2
      | .J => 0 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 1 ∧ 2 < (a : ℝ) + q.2 ∧
                (a : ℝ) + q.2 < (b : ℝ) + q.1 + 2 := by
  have hx1_pos : 0 < 1 / ((a : ℝ) + q.2) := one_div_pos.mpr hden
  have hx1_half : 1 / ((a : ℝ) + q.2) < 1 / 2 ↔ 2 < (a : ℝ) + q.2 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]; constructor <;> intro <;> linarith
  have hx2_pos : 0 < ((b : ℝ) + q.1) / ((a : ℝ) + q.2) ↔ 0 < (b : ℝ) + q.1 :=
    div_pos_iff_of_pos_right hden
  have hx2_half : ((b : ℝ) + q.1) / ((a : ℝ) + q.2) < 1 / 2 ↔
      2 * ((b : ℝ) + q.1) < (a : ℝ) + q.2 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]; constructor <;> intro <;> linarith
  have hx1_lt : 1 / ((a : ℝ) + q.2) < ((b : ℝ) + q.1) / ((a : ℝ) + q.2) ↔
      1 < (b : ℝ) + q.1 := div_lt_div_iff_of_pos_right hden
  have hx2_lt : ((b : ℝ) + q.1) / ((a : ℝ) + q.2) < 1 / ((a : ℝ) + q.2) ↔
      (b : ℝ) + q.1 < 1 := div_lt_div_iff_of_pos_right hden
  have h2x1_lt : 2 * (1 / ((a : ℝ) + q.2)) < ((b : ℝ) + q.1) / ((a : ℝ) + q.2) ↔
      2 < (b : ℝ) + q.1 := by rw [mul_one_div]; exact div_lt_div_iff_of_pos_right hden
  have hx2_lt2 : ((b : ℝ) + q.1) / ((a : ℝ) + q.2) < 2 * (1 / ((a : ℝ) + q.2)) ↔
      (b : ℝ) + q.1 < 2 := by rw [mul_one_div]; exact div_lt_div_iff_of_pos_right hden
  have hlin_lt : ((b : ℝ) + q.1) / ((a : ℝ) + q.2) < 1 - 2 * (1 / ((a : ℝ) + q.2)) ↔
      (b : ℝ) + q.1 + 2 < (a : ℝ) + q.2 := by
    rw [mul_one_div, lt_sub_iff_add_lt, ← add_div, div_lt_one hden]
  have hlin_gt : 1 - 2 * (1 / ((a : ℝ) + q.2)) < ((b : ℝ) + q.1) / ((a : ℝ) + q.2) ↔
      (a : ℝ) + q.2 < (b : ℝ) + q.1 + 2 := by
    rw [mul_one_div, sub_lt_iff_lt_add, ← add_div, one_lt_div hden]
  cases k with
  | E =>
    rw [mem_atomSetQ1_E, nijpInv_fst, nijpInv_snd, hx2_pos, hx2_half, h2x1_lt]
    exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨hx1_pos, by linarith, h2, h1⟩⟩
  | F =>
    rw [mem_atomSetQ1_F, nijpInv_fst, nijpInv_snd, hx1_lt, hx2_lt2, hlin_lt]
    exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨hx1_pos, h1, h2, h3⟩⟩
  | G =>
    rw [mem_atomSetQ1_G, nijpInv_fst, nijpInv_snd, hx1_lt, hx2_half, hlin_gt]
    exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨hx1_pos, h1, h2, h3⟩⟩
  | H => rw [mem_atomSetQ1_H, nijpInv_fst, nijpInv_snd, hx2_pos, hx2_lt, hlin_lt]
  | J => rw [mem_atomSetQ1_J, nijpInv_fst, nijpInv_snd, hx2_pos, hx2_lt, hx1_half, hlin_gt]

private def atomUnion (S : Finset (AtomKind × Quadrant)) : Set (ℝ × ℝ) :=
  ⋃ idx ∈ S, markovAtomSet idx

private lemma mem_atomUnion_empty {q : ℝ × ℝ} : q ∈ atomUnion ∅ ↔ False := by
  simp [atomUnion]

private lemma mem_atomUnion_inter {S₁ S₂ : Finset (AtomKind × Quadrant)} {q : ℝ × ℝ} :
    q ∈ atomUnion (S₁ ∩ S₂) ↔ q ∈ atomUnion S₁ ∧ q ∈ atomUnion S₂ := by
  simp only [atomUnion, mem_iUnion, Finset.mem_inter]
  refine ⟨fun ⟨idx, ⟨h1, h2⟩, hq⟩ => ⟨⟨idx, h1, hq⟩, ⟨idx, h2, hq⟩⟩,
    fun ⟨⟨idx₁, h1, hq1⟩, ⟨idx₂, h2, hq2⟩⟩ => ?_⟩
  have heq : idx₁ = idx₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (markovAtomSet_pairwise_disjoint hne) hq1 hq2
  subst heq; exact ⟨idx₁, ⟨h1, h2⟩, hq1⟩

private lemma mem_atomUnion_univ_of_open_diff {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines) :
    q ∈ atomUnion Finset.univ := by
  have hQ1 : ∀ u : ℝ × ℝ, u ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) →
      u.2 ≠ u.1 → u.2 ≠ 2 * u.1 → u.2 ≠ 1 - 2 * u.1 → ∃ k, u ∈ atomSetQ1 k := by
    rintro u ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ h1 h2 h3
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · rcases lt_or_gt_of_ne h3 with h3lt | h3gt
      · exact ⟨.H, by rw [mem_atomSetQ1_H]; exact ⟨hy0, hlt, h3lt⟩⟩
      · exact ⟨.J, by rw [mem_atomSetQ1_J]; exact ⟨hy0, hlt, hx1, h3gt⟩⟩
    · rcases lt_or_gt_of_ne h2 with h2lt | h2gt
      · rcases lt_or_gt_of_ne h3 with h3lt | h3gt
        · exact ⟨.F, by rw [mem_atomSetQ1_F]; exact ⟨hx0, hgt, h2lt, h3lt⟩⟩
        · exact ⟨.G, by rw [mem_atomSetQ1_G]; exact ⟨hx0, hgt, hy1, h3gt⟩⟩
      · exact ⟨.E, by rw [mem_atomSetQ1_E]; exact ⟨hx0, hy0, hy1, h2gt⟩⟩
  rcases hq with ⟨hopen, hnten⟩
  rw [markovTenLines_def] at hnten; simp only [mem_ofPred_eq, not_or] at hnten
  rcases hnten with ⟨hx0, hy0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩
  simp only [atomUnion, mem_iUnion, Finset.mem_univ, exists_true_left]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hy0 with hyneg | hypos
  · obtain ⟨k, hk⟩ := hQ1 (-q.1, -q.2)
      ⟨⟨by linarith, by linarith [hopen.1.1]⟩, ⟨by linarith, by linarith [hopen.2.1]⟩⟩
      (fun h => hl1 (by linarith)) (fun h => hl3 (by linarith)) (fun h => hl8 (by linarith))
    exact ⟨(k, .Q3), by rw [mem_markovAtomSet, quadrantFold_Q3]; exact hk⟩
  · obtain ⟨k, hk⟩ := hQ1 (-q.1, q.2)
      ⟨⟨by linarith, by linarith [hopen.1.1]⟩, ⟨hypos, hopen.2.2⟩⟩
      (fun h => hl2 (by linarith)) (fun h => hl4 (by linarith)) (fun h => hl5 (by linarith))
    exact ⟨(k, .Q2), by rw [mem_markovAtomSet, quadrantFold_Q2]; exact hk⟩
  · obtain ⟨k, hk⟩ := hQ1 (q.1, -q.2)
      ⟨⟨hxpos, hopen.1.2⟩, ⟨by linarith, by linarith [hopen.2.1]⟩⟩
      (fun h => hl2 (by linarith)) (fun h => hl4 (by linarith)) (fun h => hl7 (by linarith))
    exact ⟨(k, .Q4), by rw [mem_markovAtomSet, quadrantFold_Q4]; exact hk⟩
  · obtain ⟨k, hk⟩ := hQ1 (q.1, q.2)
      ⟨⟨hxpos, hopen.1.2⟩, ⟨hypos, hopen.2.2⟩⟩ hl1 hl3 hl6
    exact ⟨(k, .Q1), by rw [mem_markovAtomSet, quadrantFold_Q1]; exact hk⟩

private lemma mem_atomUnion_iff_of_atoms (S : Finset (AtomKind × Quadrant)) (P : ℝ × ℝ → Prop)
    (h : ∀ idx : AtomKind × Quadrant, ∀ q ∈ markovAtomSet idx,
      (idx ∈ S → P q) ∧ (idx ∉ S → ¬P q))
    {q : ℝ × ℝ} (hq : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion S ↔ P q := by
  simp only [atomUnion, mem_iUnion, Finset.mem_univ, exists_true_left] at hq ⊢
  rcases hq with ⟨idx, hqidx⟩
  refine ⟨fun ⟨j, hjS, hqj⟩ => ?_, fun hP => ?_⟩
  · have heq : j = idx := by
      by_contra hne
      exact Set.disjoint_left.mp (markovAtomSet_pairwise_disjoint hne) hqj hqidx
    subst heq; exact (h j q hqidx).1 hjS
  · by_cases hmem : idx ∈ S
    · exact ⟨idx, hmem, hqidx⟩
    · exact ((h idx q hqidx).2 hmem hP).elim

private def sXPos : Finset (AtomKind × Quadrant) := quadrantAtoms .Q1 ∪ quadrantAtoms .Q4
private def sXNeg : Finset (AtomKind × Quadrant) := quadrantAtoms .Q2 ∪ quadrantAtoms .Q3
private def sYPos : Finset (AtomKind × Quadrant) := quadrantAtoms .Q1 ∪ quadrantAtoms .Q2
private def sULtV : Finset (AtomKind × Quadrant) :=
  {(.E, .Q1), (.F, .Q1), (.G, .Q1)} ∪ quadrantAtoms .Q2 ∪ {(.H, .Q3), (.J, .Q3)}
private def sVLtU : Finset (AtomKind × Quadrant) :=
  {(.H, .Q1), (.J, .Q1)} ∪ {(.E, .Q3), (.F, .Q3), (.G, .Q3)} ∪ quadrantAtoms .Q4
private def s2uM1 : Finset (AtomKind × Quadrant) := {(.G, .Q2), (.J, .Q2)}
private def s2u0 : Finset (AtomKind × Quadrant) :=
  {(.E, .Q1)} ∪ quadrantAtoms .Q2 ∪ {(.F, .Q3), (.G, .Q3), (.H, .Q3), (.J, .Q3)}
private def s2u1 : Finset (AtomKind × Quadrant) :=
  quadrantAtoms .Q1 ∪ quadrantAtoms .Q2 ∪ quadrantAtoms .Q3 ∪ {(.E, .Q4), (.F, .Q4), (.H, .Q4)}

/-- Combined half-plane atom-membership characterization for the eight generating inequalities. -/
private lemma halfPlanes_iff {q : ℝ × ℝ} (hq : q ∈ atomUnion Finset.univ) :
    (q ∈ atomUnion sXPos ↔ 0 < q.1) ∧ (q ∈ atomUnion sXNeg ↔ q.1 < 0) ∧
    (q ∈ atomUnion sYPos ↔ 0 < q.2) ∧ (q ∈ atomUnion sULtV ↔ q.1 < q.2) ∧
    (q ∈ atomUnion sVLtU ↔ q.2 < q.1) ∧ (q ∈ atomUnion s2uM1 ↔ 2 * q.1 - q.2 < -1) ∧
    (q ∈ atomUnion s2u0 ↔ 2 * q.1 - q.2 < 0) ∧ (q ∈ atomUnion s2u1 ↔ 2 * q.1 - q.2 < 1) := by
  have mk : ∀ (S : Finset (AtomKind × Quadrant)) (P : ℝ × ℝ → Prop),
      (∀ idx : AtomKind × Quadrant, ∀ p ∈ markovAtomSet idx,
        (idx ∈ S → P p) ∧ (idx ∉ S → ¬P p)) →
      (q ∈ atomUnion S ↔ P q) := fun S P h => mem_atomUnion_iff_of_atoms S P h hq
  refine ⟨mk sXPos (fun p => 0 < p.1) ?_, mk sXNeg (fun p => p.1 < 0) ?_,
    mk sYPos (fun p => 0 < p.2) ?_, mk sULtV (fun p => p.1 < p.2) ?_,
    mk sVLtU (fun p => p.2 < p.1) ?_, mk s2uM1 (fun p => 2 * p.1 - p.2 < -1) ?_,
    mk s2u0 (fun p => 2 * p.1 - p.2 < 0) ?_, mk s2u1 (fun p => 2 * p.1 - p.2 < 1) ?_⟩ <;>
  (rintro ⟨k, r⟩ p hp; rw [mem_markovAtomSet] at hp;
   cases k <;> cases r <;> simp only [sXPos, sXNeg, sYPos, sULtV, sVLtU, s2uM1, s2u0, s2u1,
     quadrantAtoms, quadrantFold_Q1, quadrantFold_Q2, quadrantFold_Q3, quadrantFold_Q4,
     mem_atomSetQ1_E, mem_atomSetQ1_F, mem_atomSetQ1_G, mem_atomSetQ1_H,
     mem_atomSetQ1_J] at hp ⊢ <;>
   exact ⟨fun h => by first | exact absurd h (by decide) | linarith,
     fun h => by first | exact (h (by decide)).elim | linarith⟩)

/-! ### 4. Proof of Table 1 and Theorem 7.1 -/

private lemma table1_iff_E {a b : ℤ} {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines)
    (hu : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion (table1ImageSet .E a b) ↔
      2 < (b : ℝ) + q.1 ∧ 2 * ((b : ℝ) + q.1) < (a : ℝ) + q.2 := by
  rcases hq.1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  obtain ⟨hXP, _, _, _, _, h2m1, h20, h21⟩ := halfPlanes_iff hu
  by_cases hb1 : b ≤ 1
  · have hbr : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
    rw [show table1ImageSet .E a b = ∅ by
      rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
      mem_atomUnion_empty, false_iff, not_and]; intro h; linarith
  · by_cases hb2 : b = 2
    · subst hb2; push_cast
      by_cases ha3 : a ≤ 3
      · have har : (a : ℝ) ≤ 3 := by exact_mod_cast ha3
        rw [show table1ImageSet .E a 2 = ∅ by
          rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
          mem_atomUnion_empty, false_iff, not_and]; intro _ h; linarith
      · by_cases ha4 : a = 4
        · subst ha4; push_cast
          rw [show table1ImageSet .E 4 2 = sXPos ∩ s2u0 by rw [table1ImageSet_def]; decide,
            mem_atomUnion_inter, hXP, h20]
          exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩
        · by_cases ha5 : a = 5
          · subst ha5; push_cast
            rw [show table1ImageSet .E 5 2 = sXPos ∩ s2u1 by rw [table1ImageSet_def]; decide,
              mem_atomUnion_inter, hXP, h21]
            exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩,
              fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩
          · have har : (6 : ℝ) ≤ a := by exact_mod_cast (by omega : 6 ≤ a)
            rw [show table1ImageSet .E a 2 = sXPos by
              rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, hXP]
            exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => by linarith⟩
    · have hbr : (3 : ℝ) ≤ b := by exact_mod_cast (by omega : 3 ≤ b)
      by_cases hlt : a ≤ 2 * b - 2
      · have har : (a : ℝ) ≤ 2 * (b : ℝ) - 2 := by exact_mod_cast hlt
        rw [show table1ImageSet .E a b = ∅ by
          rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
          mem_atomUnion_empty, false_iff, not_and]; intro _ h; linarith
      · by_cases hm1 : a = 2 * b - 1
        · subst hm1; push_cast
          rw [show table1ImageSet .E (2 * b - 1) b = s2uM1 by
            rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, h2m1]
          exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => by linarith⟩
        · by_cases h0 : a = 2 * b
          · subst h0; push_cast
            rw [show table1ImageSet .E (2 * b) b = s2u0 by
              rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, h20]
            exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => by linarith⟩
          · by_cases h1 : a = 2 * b + 1
            · subst h1; push_cast
              rw [show table1ImageSet .E (2 * b + 1) b = s2u1 by
                rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, h21]
              exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => by linarith⟩
            · have har : 2 * (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : 2 * b + 2 ≤ a)
              rw [show table1ImageSet .E a b = Finset.univ by
                rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega]
              exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => hu⟩

private lemma table1_iff_F {a b : ℤ} (ha : 2 ≤ a) (hb : 0 ≤ b) {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines)
    (hu : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion (table1ImageSet .F a b) ↔
      1 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 2 ∧ (b : ℝ) + q.1 + 2 < (a : ℝ) + q.2 := by
  rcases hq.1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  obtain ⟨hXP, hXN, _, hUV, _, _, _, _⟩ := halfPlanes_iff hu
  by_cases hb1 : b = 1
  · subst hb1; push_cast
    by_cases ha2 : a = 2
    · subst ha2; push_cast
      rw [show table1ImageSet .F 2 1 = ∅ by rw [table1ImageSet_def]; decide,
        mem_atomUnion_empty, false_iff]; rintro ⟨_, _, h⟩; linarith
    · by_cases ha3 : a = 3
      · subst ha3; push_cast
        rw [show table1ImageSet .F 3 1 = sXPos ∩ sULtV by rw [table1ImageSet_def]; decide,
          mem_atomUnion_inter, hXP, hUV]
        exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
          fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
      · have har : (4 : ℝ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
        rw [show table1ImageSet .F a 1 = sXPos by
          rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, hXP]
        exact ⟨fun _ => ⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => by linarith⟩
  · by_cases hb2 : b = 2
    · subst hb2; push_cast
      by_cases ha3 : a ≤ 3
      · have har : (a : ℝ) ≤ 3 := by exact_mod_cast ha3
        rw [show table1ImageSet .F a 2 = ∅ by
          rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
          mem_atomUnion_empty, false_iff]; rintro ⟨_, _, h⟩; linarith
      · by_cases ha4 : a = 4
        · subst ha4; push_cast
          rw [show table1ImageSet .F 4 2 = sXNeg ∩ sULtV by rw [table1ImageSet_def]; decide,
            mem_atomUnion_inter, hXN, hUV]
          exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
            fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
        · have har : (5 : ℝ) ≤ a := by exact_mod_cast (by omega : 5 ≤ a)
          rw [show table1ImageSet .F a 2 = sXNeg by
            rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, hXN]
          exact ⟨fun _ => ⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => by linarith⟩
    · rw [show table1ImageSet .F a b = ∅ by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
        mem_atomUnion_empty, false_iff]
      rintro ⟨h1, h2, _⟩
      rcases (by omega : b = 0 ∨ 3 ≤ b) with rfl | hb3
      · simp at h1; linarith
      · have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
        linarith

private lemma table1_iff_G {a b : ℤ} (ha : 2 ≤ a) (hb : 0 ≤ b) {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines)
    (hu : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion (table1ImageSet .G a b) ↔
      1 < (b : ℝ) + q.1 ∧ 2 * ((b : ℝ) + q.1) < (a : ℝ) + q.2 ∧
        (a : ℝ) + q.2 < (b : ℝ) + q.1 + 2 := by
  rcases hq.1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  obtain ⟨hXP, _, _, _, hVU, h2m1, h20, h21⟩ := halfPlanes_iff hu
  by_cases hb1 : b = 1
  · subst hb1; push_cast
    by_cases ha2 : a = 2
    · subst ha2; push_cast
      rw [show table1ImageSet .G 2 1 = sXPos ∩ s2u0 by rw [table1ImageSet_def]; decide,
        mem_atomUnion_inter, hXP, h20]
      exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
    · by_cases ha3 : a = 3
      · subst ha3; push_cast
        rw [show table1ImageSet .G 3 1 = sXPos ∩ (s2u1 ∩ sVLtU) by rw [table1ImageSet_def]; decide,
          mem_atomUnion_inter, mem_atomUnion_inter, hXP, h21, hVU]
        exact ⟨fun ⟨_, _, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
          fun ⟨_, _, _⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
      · have har : (4 : ℝ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
        rw [show table1ImageSet .G a 1 = ∅ by
          rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
          mem_atomUnion_empty, false_iff]; rintro ⟨_, _, h⟩; linarith
  · by_cases hb2 : b = 2
    · subst hb2; push_cast
      by_cases ha3 : a = 3
      · subst ha3; push_cast
        rw [show table1ImageSet .G 3 2 = s2uM1 by rw [table1ImageSet_def]; decide, h2m1]
        exact ⟨fun _ => ⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => by linarith⟩
      · by_cases ha4 : a = 4
        · subst ha4; push_cast
          rw [show table1ImageSet .G 4 2 = s2u0 ∩ sVLtU by rw [table1ImageSet_def]; decide,
            mem_atomUnion_inter, h20, hVU]
          exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
            fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
        · rw [show table1ImageSet .G a 2 = ∅ by
            rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
            mem_atomUnion_empty, false_iff]
          rintro ⟨_, h2, h3⟩
          rcases (by omega : a = 2 ∨ 5 ≤ a) with rfl | ha5
          · push_cast at h2; linarith
          · have : (5 : ℝ) ≤ a := by exact_mod_cast ha5
            linarith
    · rw [show table1ImageSet .G a b = ∅ by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
        mem_atomUnion_empty, false_iff]
      rintro ⟨h1, h2, h3⟩
      rcases (by omega : b = 0 ∨ 3 ≤ b) with rfl | hb3
      · simp at h1; linarith
      · have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
        linarith

private lemma table1_iff_H {a b : ℤ} (ha : 2 ≤ a) (hb : 0 ≤ b) {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines)
    (hu : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion (table1ImageSet .H a b) ↔
      0 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 1 ∧ (b : ℝ) + q.1 + 2 < (a : ℝ) + q.2 := by
  rcases hq.1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  obtain ⟨hXP, hXN, _, hUV, _, _, _, _⟩ := halfPlanes_iff hu
  by_cases hb0 : b = 0
  · subst hb0; push_cast
    by_cases ha2 : a = 2
    · subst ha2; push_cast
      rw [show table1ImageSet .H 2 0 = sXPos ∩ sULtV by rw [table1ImageSet_def]; decide,
        mem_atomUnion_inter, hXP, hUV]
      exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
    · have har : (3 : ℝ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
      rw [show table1ImageSet .H a 0 = sXPos by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, hXP]
      exact ⟨fun _ => ⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => by linarith⟩
  · by_cases hb1 : b = 1
    · subst hb1; push_cast
      by_cases ha2 : a = 2
      · subst ha2; push_cast
        rw [show table1ImageSet .H 2 1 = ∅ by rw [table1ImageSet_def]; decide,
          mem_atomUnion_empty, false_iff]; rintro ⟨_, _, h⟩; linarith
      · by_cases ha3 : a = 3
        · subst ha3; push_cast
          rw [show table1ImageSet .H 3 1 = sXNeg ∩ sULtV by rw [table1ImageSet_def]; decide,
            mem_atomUnion_inter, hXN, hUV]
          exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith⟩,
            fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
        · have har : (4 : ℝ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
          rw [show table1ImageSet .H a 1 = sXNeg by
            rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega, hXN]
          exact ⟨fun _ => ⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => by linarith⟩
    · have hbr : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
      rw [show table1ImageSet .H a b = ∅ by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
        mem_atomUnion_empty, false_iff]; rintro ⟨_, h, _⟩; linarith

private lemma table1_iff_J {a b : ℤ} (ha : 2 ≤ a) (hb : 0 ≤ b) {q : ℝ × ℝ}
    (hq : q ∈ (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) \ markovTenLines)
    (hu : q ∈ atomUnion Finset.univ) :
    q ∈ atomUnion (table1ImageSet .J a b) ↔
      0 < (b : ℝ) + q.1 ∧ (b : ℝ) + q.1 < 1 ∧ 2 < (a : ℝ) + q.2 ∧
        (a : ℝ) + q.2 < (b : ℝ) + q.1 + 2 := by
  rcases hq.1 with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  obtain ⟨hXP, hXN, hYP, _, hVU, _, _, _⟩ := halfPlanes_iff hu
  by_cases hb0 : b = 0
  · subst hb0; push_cast
    by_cases ha2 : a = 2
    · subst ha2; push_cast
      rw [show table1ImageSet .J 2 0 = sXPos ∩ (sYPos ∩ sVLtU) by rw [table1ImageSet_def]; decide,
        mem_atomUnion_inter, mem_atomUnion_inter, hXP, hYP, hVU]
      exact ⟨fun ⟨_, _, _⟩ => ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨_, _, _, _⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    · have har : (3 : ℝ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
      rw [show table1ImageSet .J a 0 = ∅ by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
        mem_atomUnion_empty, false_iff]; rintro ⟨_, _, _, h⟩; linarith
  · by_cases hb1 : b = 1
    · subst hb1; push_cast
      by_cases ha2 : a = 2
      · subst ha2; push_cast
        rw [show table1ImageSet .J 2 1 = sXNeg ∩ sYPos by rw [table1ImageSet_def]; decide,
          mem_atomUnion_inter, hXN, hYP]
        exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith, by linarith⟩,
          fun ⟨_, _, _, _⟩ => ⟨by linarith, by linarith⟩⟩
      · by_cases ha3 : a = 3
        · subst ha3; push_cast
          rw [show table1ImageSet .J 3 1 = sXNeg ∩ sVLtU by rw [table1ImageSet_def]; decide,
            mem_atomUnion_inter, hXN, hVU]
          exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith, by linarith, by linarith⟩,
            fun ⟨_, _, _, _⟩ => ⟨by linarith, by linarith⟩⟩
        · have har : (4 : ℝ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
          rw [show table1ImageSet .J a 1 = ∅ by
            rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
            mem_atomUnion_empty, false_iff]; rintro ⟨_, _, _, h⟩; linarith
    · have hbr : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
      rw [show table1ImageSet .J a b = ∅ by
        rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega,
        mem_atomUnion_empty, false_iff]; rintro ⟨_, h, _, _⟩; linarith

/-- Complete first-quadrant Markov transition table: for every first-quadrant atom `k` and
admissible cylinder digits `a ≥ 2`, `b ≥ 0`, the image of `markovAtomSet (k, .Q1) ∩ C_{a, b}`
under `nijpMap2` agrees up to Lebesgue measure zero with `⋃ idx ∈ table1ImageSet k a b,
markovAtomSet idx`. -/
theorem volume_symmDiff_nijpMap2_Q1_eq_zero (k : AtomKind) {a b : ℤ} (ha : 2 ≤ a) (hb : 0 ≤ b) :
    volume (symmDiff (nijpMap2 '' (markovAtomSet (k, .Q1) ∩ nijpCylinder2 a b))
      (⋃ idx ∈ table1ImageSet k a b, markovAtomSet idx)) = 0 := by
  refine volume_symmDiff_nijpMap2_image_eq_zero_of_atom (k, .Q1) a b (table1ImageSet k a b) ?_
  intro q hq
  have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hden : 0 < (a : ℝ) + q.2 := by linarith [hq.1.2.1]
  have hu : q ∈ atomUnion Finset.univ := mem_atomUnion_univ_of_open_diff hq
  rw [mem_markovAtomSet, quadrantFold_Q1, mem_atomSetQ1_nijpInv_iff k hden,
    and_iff_right (ne_of_gt hden)]
  change q ∈ atomUnion (table1ImageSet k a b) ↔ _
  cases k with
  | E => exact table1_iff_E hq hu
  | F => exact table1_iff_F ha hb hq hu
  | G => exact table1_iff_G ha hb hq hu
  | H => exact table1_iff_H ha hb hq hu
  | J => exact table1_iff_J ha hb hq hu

/-- The 20 polygonal atoms bounded by the ten lines `x₁ = 0`, `x₂ = 0`, `x₂ = ±x₁`, `x₂ = ±2x₁`,
and `x₂ = ±1 ± 2x₁` form a Markov partition for the 2-dimensional NIJP map `T_0`. -/
theorem nijp_markov_partition : IsNIJPMarkovPartition markovAtomSet :=
  nijp_markov_of_Q1_admissible fun k _ _ ha hb =>
    ⟨table1ImageSet k _ _, volume_symmDiff_nijpMap2_Q1_eq_zero k ha hb⟩

/-! ### 5. Named Table 1 corollaries and full cylinders -/

/-- Type 1 transition for `C_{2, 0, H_1}`: `T_0(H_1 ∩ C_{2, 0}) = E_1 ∪ F_1 ∪ G_1` up to
Lebesgue measure zero. -/
theorem nijpMap2_type1_C20H1 :
    volume (symmDiff (nijpMap2 '' (markovAtomSet (.H, .Q1) ∩ nijpCylinder2 2 0))
      (markovAtomSet (.E, .Q1) ∪ markovAtomSet (.F, .Q1) ∪ markovAtomSet (.G, .Q1))) = 0 := by
  have h := volume_symmDiff_nijpMap2_Q1_eq_zero .H (a := 2) (b := 0) (by omega) (by omega)
  have heq : (⋃ idx ∈ table1ImageSet .H 2 0, markovAtomSet idx) =
      markovAtomSet (.E, .Q1) ∪ markovAtomSet (.F, .Q1) ∪ markovAtomSet (.G, .Q1) := by
    rw [table1ImageSet_def]; ext p; simp [or_assoc]
  rwa [heq] at h

/-- Type 9 transition for `C_{3, 2, G_1}`: `T_0(G_1 ∩ C_{3, 2}) = G_2 ∪ J_2` up to Lebesgue
measure zero. -/
theorem nijpMap2_type9_C32G1 :
    volume (symmDiff (nijpMap2 '' (markovAtomSet (.G, .Q1) ∩ nijpCylinder2 3 2))
      (markovAtomSet (.G, .Q2) ∪ markovAtomSet (.J, .Q2))) = 0 := by
  have h := volume_symmDiff_nijpMap2_Q1_eq_zero .G (a := 3) (b := 2) (by omega) (by omega)
  have heq : (⋃ idx ∈ table1ImageSet .G 3 2, markovAtomSet idx) =
      markovAtomSet (.G, .Q2) ∪ markovAtomSet (.J, .Q2) := by
    rw [table1ImageSet_def]; ext p; simp
  rwa [heq] at h

/-- Type 15 full cylinders: for `b ≥ 3` and `a ≥ 2b + 2`, the image of `E_1 ∩ C_{a, b}` under
`T_0` covers the full square `C = [-1/2, 1/2]^2` up to Lebesgue measure zero. -/
theorem nijpMap2_type15_full {a b : ℤ} (hb : 3 ≤ b) (ha : 2 * b + 2 ≤ a) :
    volume (symmDiff (nijpMap2 '' (markovAtomSet (.E, .Q1) ∩ nijpCylinder2 a b))
      nijpSquare) = 0 := by
  have h1 := volume_symmDiff_nijpMap2_Q1_eq_zero .E (a := a) (b := b) (by omega) (by omega)
  have htab : table1ImageSet .E a b = Finset.univ := by
    rw [table1ImageSet_def]; dsimp only; split_ifs <;> first | rfl | omega
  rw [htab] at h1
  have hu : (⋃ idx ∈ (Finset.univ : Finset (AtomKind × Quadrant)), markovAtomSet idx) =
      ⋃ idx : AtomKind × Quadrant, markovAtomSet idx := by simp
  rw [hu] at h1
  have hsub : symmDiff (nijpMap2 '' (markovAtomSet (.E, .Q1) ∩ nijpCylinder2 a b)) nijpSquare ⊆
      symmDiff (nijpMap2 '' (markovAtomSet (.E, .Q1) ∩ nijpCylinder2 a b))
        (⋃ idx : AtomKind × Quadrant, markovAtomSet idx) ∪
      symmDiff (⋃ idx : AtomKind × Quadrant, markovAtomSet idx) nijpSquare := by
    intro p hp
    by_cases hmid : p ∈ ⋃ idx : AtomKind × Quadrant, markovAtomSet idx
    · exact hp.elim (fun h => .inr (.inl ⟨hmid, h.2⟩)) (fun h => .inl (.inr ⟨hmid, h.2⟩))
    · exact hp.elim (fun h => .inl (.inl ⟨h.1, hmid⟩)) (fun h => .inr (.inr ⟨h.1, hmid⟩))
  exact measure_mono_null hsub (measure_union_null h1 volume_symmDiff_iUnion_markovAtomSet_eq_zero)

/-! ### 6. Digit-restriction corollaries -/

/-- Any point in the first-quadrant part `(H_1 ∪ J_1) ∩ C_{2, 0}` of the `(2, 0)` cylinder is
mapped by `T_0` into the open first quadrant `(0, 1/2)^2`, so its next NIJP digit pair `(a', b')`
satisfies `a' ≥ 2` and `b' ≥ 0`. -/
theorem nijp_digit_20_followed_by_nonneg {p : ℝ × ℝ}
    (hp : p ∈ (markovAtomSet (.H, .Q1) ∪ markovAtomSet (.J, .Q1)) ∩ nijpCylinder2 2 0) :
    2 ≤ nearestInt (1 / (nijpMap2 p).1) ∧ 0 ≤ nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) := by
  rcases hp with ⟨hpA, hpC⟩
  rw [mem_nijpCylinder2] at hpC; rcases hpC with ⟨_, _, ha, hb⟩
  have hbounds : 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 := by
    rcases hpA with hpH | hpJ
    · rw [mem_markovAtomSet, quadrantFold_Q1, mem_atomSetQ1_H] at hpH
      exact ⟨hpH.1, hpH.2.1, by linarith⟩
    · rw [mem_markovAtomSet, quadrantFold_Q1, mem_atomSetQ1_J] at hpJ
      exact ⟨hpJ.1, hpJ.2.1, hpJ.2.2.1⟩
  have hp1_pos : 0 < p.1 := by linarith
  have hb' := (nearestInt_eq_iff _ _).mp hb
  have hu_pos : 0 < (nijpMap2 p).1 := by
    rw [nijpMap2_fst, hb, Int.cast_zero, sub_zero]; exact div_pos hbounds.1 hp1_pos
  have hu_lt : (nijpMap2 p).1 < 1 / 2 := by
    rw [nijpMap2_fst, hb, Int.cast_zero, sub_zero]; linarith [hb'.2]
  have hv_pos : 0 < (nijpMap2 p).2 := by
    rw [nijpMap2_snd, ha, Int.cast_ofNat]
    have : 2 < 1 / p.1 := by rw [lt_div_iff₀ hp1_pos]; linarith
    linarith
  have ha'_eq := (nearestInt_eq_iff (1 / (nijpMap2 p).1)
    (nearestInt (1 / (nijpMap2 p).1))).mp rfl
  have hb'_eq := (nearestInt_eq_iff ((nijpMap2 p).2 / (nijpMap2 p).1)
    (nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1))).mp rfl
  have hinv : 2 < 1 / (nijpMap2 p).1 := by rw [lt_div_iff₀ hu_pos]; linarith
  have hrat : 0 < (nijpMap2 p).2 / (nijpMap2 p).1 := div_pos hv_pos hu_pos
  have ha'_int : (1 : ℤ) < nearestInt (1 / (nijpMap2 p).1) := by
    exact_mod_cast (by linarith [ha'_eq.2] : (1 : ℝ) < (nearestInt (1 / (nijpMap2 p).1) : ℝ))
  have hb'_int : (-1 : ℤ) < nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) := by
    exact_mod_cast (by linarith [hb'_eq.2] :
      (-1 : ℝ) < (nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) : ℝ))
  exact ⟨by omega, by omega⟩

/-- Every point `p ∈ C_{3, 2}` has next NIJP digit pair
`(a', b') ∈ {(-2, 0), (-2, -1), (-3, -1), (-3, -2), (-4, -2)}`. -/
theorem nijp_digit_32_followed_by {p : ℝ × ℝ} (hp : p ∈ nijpCylinder2 3 2) :
    (nearestInt (1 / (nijpMap2 p).1), nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1)) ∈
      ({(-2, 0), (-2, -1), (-3, -1), (-3, -2), (-4, -2)} : Finset (ℤ × ℤ)) := by
  rw [mem_nijpCylinder2] at hp; rcases hp with ⟨hpSq, _, ha, hb⟩
  rw [mem_nijpSquare] at hpSq
  have ha' := (nearestInt_eq_iff _ _).mp ha
  have hb' := (nearestInt_eq_iff _ _).mp hb
  push_cast at ha' hb'
  have hp1_pos : 0 < p.1 := by
    by_contra hle; push Not at hle
    have : 1 / p.1 ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith [ha'.1]
  set u : ℝ := (nijpMap2 p).1; set v : ℝ := (nijpMap2 p).2
  have hu_eq : u = p.2 / p.1 - 2 := by simp only [u, nijpMap2_fst, hb, Int.cast_ofNat]
  have hv_eq : v = 1 / p.1 - 3 := by simp only [v, nijpMap2_snd, ha, Int.cast_ofNat]
  have hu_ge : -1 / 2 ≤ u := by linarith [hb'.1]
  have hv_lt : v < 1 / 2 := by linarith [ha'.2]
  have h2u : 2 * u + 1 ≤ v := by
    have h1 : 2 * (p.2 / p.1) ≤ 1 / p.1 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hpSq.2.2.2]) (le_of_lt hp1_pos)
    linarith
  have hu_neg : u < 0 := by linarith
  have hinv_le : 1 / u ≤ -2 := by rw [div_le_iff_of_neg hu_neg]; linarith
  have hinv_gt : -4 < 1 / u := by rw [lt_div_iff_of_neg hu_neg]; linarith
  have hrat_le : v / u ≤ 2 + 1 / u := by
    rw [div_le_iff_of_neg hu_neg]
    have hmul : (2 + 1 / u) * u = 2 * u + 1 := by field_simp [ne_of_lt hu_neg]
    linarith
  have hrat_gt : (1 / u) / 2 < v / u := by
    rw [lt_div_iff_of_neg hu_neg]
    have hmul : (1 / u) / 2 * u = 1 / 2 := by field_simp [ne_of_lt hu_neg]
    linarith
  set a' : ℤ := nearestInt (1 / u); set b' : ℤ := nearestInt (v / u)
  have ha'_bnd := (nearestInt_eq_iff (1 / u) a').mp rfl
  have hb'_bnd := (nearestInt_eq_iff (v / u) b').mp rfl
  have ha'_ge : (-5 : ℤ) < a' := by exact_mod_cast (by linarith [ha'_bnd.2] : (-5 : ℝ) < a')
  have ha'_le : a' < (-1 : ℤ) := by exact_mod_cast (by linarith [ha'_bnd.1] : (a' : ℝ) < -1)
  rcases (by omega : a' = -2 ∨ a' = -3 ∨ a' = -4) with ha2 | ha3 | ha4
  · rw [ha2] at ha'_bnd ⊢; push_cast at ha'_bnd
    have hb_ge : (-2 : ℤ) < b' := by exact_mod_cast (by linarith [hb'_bnd.2] : (-2 : ℝ) < b')
    have hb_le : b' < (1 : ℤ) := by exact_mod_cast (by linarith [hb'_bnd.1] : (b' : ℝ) < 1)
    rcases (by omega : b' = 0 ∨ b' = -1) with h | h <;> rw [h] <;> decide
  · rw [ha3] at ha'_bnd ⊢; push_cast at ha'_bnd
    have hb_ge : (-3 : ℤ) < b' := by exact_mod_cast (by linarith [hb'_bnd.2] : (-3 : ℝ) < b')
    have hb_le : b' < (0 : ℤ) := by exact_mod_cast (by linarith [hb'_bnd.1] : (b' : ℝ) < 0)
    rcases (by omega : b' = -1 ∨ b' = -2) with h | h <;> rw [h] <;> decide
  · rw [ha4] at ha'_bnd ⊢; push_cast at ha'_bnd
    have hb_ge : (-3 : ℤ) < b' := by exact_mod_cast (by linarith [hb'_bnd.2] : (-3 : ℝ) < b')
    have hb_le : b' < (-1 : ℤ) := by exact_mod_cast (by linarith [hb'_bnd.1] : (b' : ℝ) < -1)
    rw [(by omega : b' = -2)]; decide

/-- Counterexample to the unrestricted `(2, 0)` sign claim at `Wine.tex:2487`: the cylinder
`C_{2, 0}` also intersects the fourth quadrant `H_4 ∪ J_4`, which maps into `Q_2`, so a point
in `C_{2, 0}` can be followed by strictly negative digits, witnessed by `p = (9/20, -1/10)`
whose next digit pair is `(-4, -1)`. -/
theorem nijp_digit_20_literal_nonneg_false :
    ¬ (∀ p ∈ nijpCylinder2 2 0, (nijpMap2 p).1 ≠ 0 →
      0 ≤ nearestInt (1 / (nijpMap2 p).1) ∧
      0 ≤ nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1)) := by
  intro h
  have hp : ((9 / 20 : ℝ), (-1 / 10 : ℝ)) ∈ nijpCylinder2 2 0 := by
    rw [mem_nijpCylinder2, mem_nijpSquare]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
    · rw [nearestInt_eq_iff]; norm_num
    · rw [nearestInt_eq_iff]; norm_num
  have h1 : (nijpMap2 (9 / 20, -1 / 10)).1 = -2 / 9 := by
    rw [nijpMap2_fst]
    have hb : nearestInt ((-1 / 10 : ℝ) / (9 / 20 : ℝ)) = 0 := by
      rw [nearestInt_eq_iff]; norm_num
    rw [hb]; norm_num
  have hneg := (h (9 / 20, -1 / 10) hp (by rw [h1]; norm_num)).1
  have ha' : nearestInt (1 / (nijpMap2 (9 / 20, -1 / 10)).1) = -4 := by
    rw [h1, nearestInt_eq_iff]; norm_num
  rw [ha'] at hneg; omega

/-- Repaired full-cylinder transition rule for `(2, 0)`: for every `p ∈ C_{2, 0}` with
`p.1 < 1/2` and `(T_0 p).1 ≠ 0`, the next digit pair `(a', b')` lies either in the first-quadrant
range `a' ≥ 2, b' ≥ 0` (when `p.2 > 0`) or in the second-quadrant range `a' ≤ -2, b' ≤ 0`
(when `p.2 < 0`). -/
theorem nijp_digit_20_followed_by {p : ℝ × ℝ} (hp : p ∈ nijpCylinder2 2 0)
    (hp1_lt : p.1 < 1 / 2) (hu_ne : (nijpMap2 p).1 ≠ 0) :
    (2 ≤ nearestInt (1 / (nijpMap2 p).1) ∧
      0 ≤ nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1)) ∨
    (nearestInt (1 / (nijpMap2 p).1) ≤ -2 ∧
      nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) ≤ 0) := by
  rw [mem_nijpCylinder2] at hp; rcases hp with ⟨_, _, ha, hb⟩
  have ha' := (nearestInt_eq_iff _ _).mp ha; have hb' := (nearestInt_eq_iff _ _).mp hb
  push_cast at ha' hb'
  have hp1_pos : 0 < p.1 := by
    by_contra hle; push Not at hle
    have : 1 / p.1 ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith [ha'.1]
  have hu_eq : (nijpMap2 p).1 = p.2 / p.1 := by rw [nijpMap2_fst, hb, Int.cast_zero, sub_zero]
  have hv_pos : 0 < (nijpMap2 p).2 := by
    rw [nijpMap2_snd, ha, Int.cast_ofNat]
    have : 2 < 1 / p.1 := by rw [lt_div_iff₀ hp1_pos]; linarith
    linarith
  have ha'_bnd := (nearestInt_eq_iff (1 / (nijpMap2 p).1) _).mp rfl
  have hb'_bnd := (nearestInt_eq_iff ((nijpMap2 p).2 / (nijpMap2 p).1) _).mp rfl
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · right
    have hinv : 1 / (nijpMap2 p).1 ≤ -2 := by
      rw [div_le_iff_of_neg hu_neg]; linarith [hb'.1, hu_eq]
    have hrat : (nijpMap2 p).2 / (nijpMap2 p).1 < 0 := div_neg_of_pos_of_neg hv_pos hu_neg
    have h1 : nearestInt (1 / (nijpMap2 p).1) < (-1 : ℤ) := by
      exact_mod_cast (by linarith [ha'_bnd.1] : (nearestInt (1 / (nijpMap2 p).1) : ℝ) < -1)
    have h2 : nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) < (1 : ℤ) := by
      exact_mod_cast (by linarith [hb'_bnd.1] :
        (nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) : ℝ) < 1)
    exact ⟨by omega, by omega⟩
  · left
    have hinv : 2 < 1 / (nijpMap2 p).1 := by
      rw [lt_div_iff₀ hu_pos]; linarith [hb'.2, hu_eq]
    have hrat : 0 < (nijpMap2 p).2 / (nijpMap2 p).1 := div_pos hv_pos hu_pos
    have h1 : (1 : ℤ) < nearestInt (1 / (nijpMap2 p).1) := by
      exact_mod_cast (by linarith [ha'_bnd.2] : (1 : ℝ) < (nearestInt (1 / (nijpMap2 p).1) : ℝ))
    have h2 : (-1 : ℤ) < nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) := by
      exact_mod_cast (by linarith [hb'_bnd.2] :
        (-1 : ℝ) < (nearestInt ((nijpMap2 p).2 / (nijpMap2 p).1) : ℝ))
    exact ⟨by omega, by omega⟩

/-- Counterexample to the sign claim `b'' ≤ 0` for the two-step transition `(3, 2) → (-2, 0)` at
`Wine.tex:2487`: at `p = (46/147, 24/49) ∈ C_{3, 2}`, we have `T_0(p) = (-10/23, 9/46) ∈ C_{-2, 0}`
and `T_0^2(p) = (-9/20, -3/10) ∈ J_3`, whose next digit pair is `(-2, 1)` with `b'' = 1 > 0`. -/
theorem nijp_digit_32_neg20_literal_nonpos_false :
    ¬ (∀ p ∈ nijpCylinder2 3 2, nijpMap2 p ∈ nijpCylinder2 (-2) 0 →
      (nijpMap2 (nijpMap2 p)).1 ≠ 0 →
      nearestInt (1 / (nijpMap2 (nijpMap2 p)).1) ≤ 0 ∧
      nearestInt ((nijpMap2 (nijpMap2 p)).2 / (nijpMap2 (nijpMap2 p)).1) ≤ 0) := by
  intro h
  have hp : ((46 / 147 : ℝ), (24 / 49 : ℝ)) ∈ nijpCylinder2 3 2 := by
    rw [mem_nijpCylinder2, mem_nijpSquare]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
    · rw [nearestInt_eq_iff]; norm_num
    · rw [nearestInt_eq_iff]; norm_num
  have hTp : nijpMap2 (46 / 147, 24 / 49) = (-10 / 23, 9 / 46) := by
    ext <;> simp only [nijpMap2_fst, nijpMap2_snd]
    · have hb : nearestInt ((24 / 49 : ℝ) / (46 / 147 : ℝ)) = 2 := by
        rw [nearestInt_eq_iff]; norm_num
      rw [hb]; norm_num
    · have ha : nearestInt (1 / (46 / 147 : ℝ)) = 3 := by rw [nearestInt_eq_iff]; norm_num
      rw [ha]; norm_num
  have hq : nijpMap2 (46 / 147, 24 / 49) ∈ nijpCylinder2 (-2) 0 := by
    rw [hTp, mem_nijpCylinder2, mem_nijpSquare]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
    · rw [nearestInt_eq_iff]; norm_num
    · rw [nearestInt_eq_iff]; norm_num
  have hT2p : nijpMap2 (nijpMap2 (46 / 147, 24 / 49)) = (-9 / 20, -3 / 10) := by
    rw [hTp]; ext <;> simp only [nijpMap2_fst, nijpMap2_snd]
    · have hb : nearestInt ((9 / 46 : ℝ) / (-10 / 23 : ℝ)) = 0 := by
        rw [nearestInt_eq_iff]; norm_num
      rw [hb]; norm_num
    · have ha : nearestInt (1 / (-10 / 23 : ℝ)) = -2 := by rw [nearestInt_eq_iff]; norm_num
      rw [ha]; norm_num
  have hbad := (h (46 / 147, 24 / 49) hp hq (by rw [hT2p]; norm_num)).2
  have hb'' : nearestInt ((nijpMap2 (nijpMap2 (46 / 147, 24 / 49))).2 /
      (nijpMap2 (nijpMap2 (46 / 147, 24 / 49))).1) = 1 := by
    rw [hT2p, nearestInt_eq_iff]; norm_num
  rw [hb''] at hbad; omega

/-- Repaired two-step transition rule for `(3, 2) → (-2, 0)` (`Wine.tex:2487`): if `p ∈ C_{3, 2}`
and `q = T_0(p) ∈ C_{-2, 0}` with `r = T_0(q)` having `r.1 ≠ 0`, then `r` satisfies
`-1/2 ≤ r.1 ≤ r.2 ≤ 0` (lying in `H_3 ∪ J_3` off the boundary lines) and its next digit pair
`(a'', b'')` satisfies `a'' ≤ -2` and `b'' ∈ {0, 1}`. -/
theorem nijp_digit_32_neg20_followed_by {p : ℝ × ℝ}
    (hp : p ∈ nijpCylinder2 3 2) (hq : nijpMap2 p ∈ nijpCylinder2 (-2) 0)
    (hr1_ne : (nijpMap2 (nijpMap2 p)).1 ≠ 0) :
    let r := nijpMap2 (nijpMap2 p)
    (-1 / 2 ≤ r.1 ∧ r.1 ≤ r.2 ∧ r.2 ≤ 0) ∧
    nearestInt (1 / r.1) ≤ -2 ∧
    (nearestInt (r.2 / r.1) = 0 ∨ nearestInt (r.2 / r.1) = 1) := by
  rw [mem_nijpCylinder2] at hp hq
  rcases hp with ⟨hpSq, _, ha, hb⟩; rcases hq with ⟨hqSq, _, ha', hb'⟩
  rw [mem_nijpSquare] at hpSq hqSq
  have ha_b := (nearestInt_eq_iff _ _).mp ha; have hb_b := (nearestInt_eq_iff _ _).mp hb
  have ha'_b := (nearestInt_eq_iff _ _).mp ha'; have hb'_b := (nearestInt_eq_iff _ _).mp hb'
  push_cast at ha_b hb_b ha'_b hb'_b
  have hp1_pos : 0 < p.1 := by
    by_contra hle; push Not at hle
    have : 1 / p.1 ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith [ha_b.1]
  set q := nijpMap2 p; set r := nijpMap2 q
  have hq1 : q.1 = p.2 / p.1 - 2 := by simp only [q, nijpMap2_fst, hb, Int.cast_ofNat]
  have hq2 : q.2 = 1 / p.1 - 3 := by simp only [q, nijpMap2_snd, ha, Int.cast_ofNat]
  have h2q : 2 * q.1 + 1 ≤ q.2 := by
    have h1 : 2 * (p.2 / p.1) ≤ 1 / p.1 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hpSq.2.2.2]) (le_of_lt hp1_pos)
    linarith
  have hq1_neg : q.1 < 0 := by linarith [ha_b.2, hq2, h2q]
  have hr1 : r.1 = q.2 / q.1 := by simp only [r, nijpMap2_fst, hb', Int.cast_zero, sub_zero]
  have hr2 : r.2 = 1 / q.1 + 2 := by
    simp only [r, nijpMap2_snd, ha']; push_cast; ring
  have hr1_le_hr2 : r.1 ≤ r.2 := by
    rw [hr1, hr2, div_le_iff_of_neg hq1_neg]
    have hmul : (1 / q.1 + 2) * q.1 = 1 + 2 * q.1 := by field_simp [ne_of_lt hq1_neg]
    linarith
  have hr2_le : r.2 ≤ 0 := by
    rw [hr2]; have : 1 / q.1 ≤ -2 := by rw [div_le_iff_of_neg hq1_neg]; linarith [hqSq.1]
    linarith
  have hq2_nonneg : 0 ≤ q.2 := by linarith [hqSq.1, h2q]
  have hr1_neg : r.1 < 0 := by
    have hr1_le : r.1 ≤ 0 := by rw [hr1]; exact div_nonpos_of_nonneg_of_nonpos hq2_nonneg hq1_neg.le
    exact lt_of_le_of_ne hr1_le hr1_ne
  have hr1_ge : -1 / 2 ≤ r.1 := by
    have hr1' : r.1 = (nijpMap2 p).2 / (nijpMap2 p).1 := hr1
    linarith [hb'_b.1, hr1']
  have ha''_bnd := (nearestInt_eq_iff (1 / r.1) _).mp rfl
  have hb''_bnd := (nearestInt_eq_iff (r.2 / r.1) _).mp rfl
  have hinv : 1 / r.1 ≤ -2 := by rw [div_le_iff_of_neg hr1_neg]; linarith
  have hrat_nn : 0 ≤ r.2 / r.1 := div_nonneg_of_nonpos hr2_le hr1_neg.le
  have hrat_le : r.2 / r.1 ≤ 1 := by rw [div_le_iff_of_neg hr1_neg]; linarith
  have ha''_lt : nearestInt (1 / r.1) < (-1 : ℤ) := by
    exact_mod_cast (by linarith [ha''_bnd.1] : (nearestInt (1 / r.1) : ℝ) < -1)
  have hb''_gt : (-1 : ℤ) < nearestInt (r.2 / r.1) := by
    exact_mod_cast (by linarith [hb''_bnd.2] : (-1 : ℝ) < (nearestInt (r.2 / r.1) : ℝ))
  have hb''_lt : nearestInt (r.2 / r.1) < (2 : ℤ) := by
    exact_mod_cast (by linarith [hb''_bnd.1] : (nearestInt (r.2 / r.1) : ℝ) < 2)
  exact ⟨⟨hr1_ge, hr1_le_hr2, hr2_le⟩, by omega, by omega⟩

end

end Papers.arxiv_2303_07777
