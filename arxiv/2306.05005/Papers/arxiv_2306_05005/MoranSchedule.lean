module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Papers.arxiv_2306_05005.Basic

/-!
# Combinatorial Schedule Bounds and Topological Properties of the Moran Fractal

This module establishes the combinatorial schedule inequalities, chunk decomposition, marker
bounds, level-time growth estimates, and word prefix cardinality for `MoranSchedule`, together with
nestedness (`Antitone`), closedness, and compactness of the recursive level sets
`moranLevel G f ε y` and limiting Moran-like fractal `moranFractal G f ε y`.

## Main declarations

- `Papers.arxiv_2306_05005.MoranSchedule.levelTime_mono`: monotonicity of `levelTime`.
- `Papers.arxiv_2306_05005.MoranSchedule.card_prefix_eq`: word prefix cardinality
  `Fintype.card (G.Prefix k) = ∏ i : Fin k, (G.S i).card ^ G.N i`.
- `Papers.arxiv_2306_05005.MoranSchedule.chunk_decompose`,
  `Papers.arxiv_2306_05005.MoranSchedule.chunk_end_lt_hatLen`,
  `Papers.arxiv_2306_05005.MoranSchedule.marker_lt_hatLen`: intra-block chunk and marker index
  bounds.
- `Papers.arxiv_2306_05005.MoranSchedule.blockStart_add_hatLen_le_blockStart_succ`,
  `Papers.arxiv_2306_05005.MoranSchedule.blockStart_add_hatLen_le_levelTime_succ`,
  `Papers.arxiv_2306_05005.MoranSchedule.levelTime_ge`: inter-block gap and linear level-time
  lower bounds.
- `Papers.arxiv_2306_05005.moranLevel_antitone`,
  `Papers.arxiv_2306_05005.isClosed_moranLevel`,
  `Papers.arxiv_2306_05005.isClosed_moranFractal`,
  `Papers.arxiv_2306_05005.isCompact_moranFractal`: nestedness, closedness, and compactness of
  level sets and `moranFractal`.

## Source correspondence

Corresponds to the combinatorial schedule estimates and level set properties in Section 3.1.1 and
Lemma 3.2 of `arXiv:2306.05005`.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics Set Filter Topology

section Schedule

namespace MoranSchedule

variable {X : Type*} (G : MoranSchedule X)

/-- Monotonicity of `MoranSchedule.levelTime`. -/
lemma levelTime_mono : Monotone G.levelTime :=
  monotone_nat_of_le_succ fun k ↦ by rw [levelTime_succ]; exact Nat.le_add_right _ _

/-- Cardinality of `G.Prefix k` equals `∏ i : Fin k, (G.S i).card ^ G.N i`. -/
theorem card_prefix_eq (k : ℕ) :
    Fintype.card (G.Prefix k) = ∏ i : Fin k, (G.S i).card ^ G.N i := by
  simp only [MoranSchedule.prefix_def, Fintype.card_pi, Fintype.card_coe, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma two_le_chunks {i : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) : 2 ≤ G.chunks i := by
  rw [chunks_def]
  have hq : 1 ≤ (G.n i - 1) / G.M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  omega

lemma chunks_sub_one_mul_lt {i : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) :
    (G.chunks i - 1) * G.M < G.n i := by
  rw [chunks_def, Nat.add_sub_cancel]
  have hdiv := Nat.div_mul_le_self (G.n i - 1) G.M
  omega

lemma le_chunks_mul {i : ℕ} (hM : 1 ≤ G.M) :
    G.n i ≤ G.chunks i * G.M := by
  rw [chunks_def, add_mul, one_mul]
  have hlt := Nat.lt_div_mul_add hM (a := G.n i - 1)
  omega

lemma chunkLen_pos {i r : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) :
    1 ≤ G.chunkLen i r := by
  rw [chunkLen_def]
  split_ifs with hlt
  · exact hM
  · have hlt_m := G.chunks_sub_one_mul_lt hM hn
    omega

lemma chunkLen_le {i r : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) :
    G.chunkLen i r ≤ G.M := by
  rw [chunkLen_def]
  split_ifs with hlt
  · exact le_rfl
  · have hcm := G.le_chunks_mul (i := i) hM
    have h2c : 2 ≤ G.chunks i := G.two_le_chunks hM hn
    have hsub : G.chunks i * G.M = (G.chunks i - 1) * G.M + G.M := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega

lemma chunk_decompose {i t : ℕ} (hM : 1 ≤ G.M) (ht : t < G.n i) :
    ∃ r < G.chunks i, ∃ s < G.chunkLen i r, r * G.M + s = t := by
  have hcm := G.le_chunks_mul (i := i) hM
  let r := t / G.M
  let s := t % G.M
  have hr : r < G.chunks i := (Nat.div_lt_iff_lt_mul hM).mpr (lt_of_lt_of_le ht hcm)
  have hrs : r * G.M + s = t := by
    dsimp only [r, s]; rw [mul_comm]; exact Nat.div_add_mod t G.M
  have hs : s < G.chunkLen i r := by
    rw [chunkLen_def]
    split_ifs with hlt
    · exact Nat.mod_lt t hM
    · have hc : r = G.chunks i - 1 :=
        Nat.le_antisymm (Nat.le_sub_one_of_lt hr) (Nat.sub_le_of_le_add (Nat.not_lt.mp hlt))
      have hsub : (G.chunks i - 1) * G.M + s = t := hc ▸ hrs
      omega
  exact ⟨r, hr, s, hs, hrs⟩

lemma chunk_end_lt_hatLen {i r s : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) (hr : r < G.chunks i)
    (hs : s < G.chunkLen i r) : G.chunkRelStart r + s < G.hatLen i := by
  rw [chunkRelStart_def, hatLen_def]
  rw [chunkLen_def] at hs
  split_ifs at hs with hlt
  · have hle : r + 1 ≤ G.chunks i - 1 := by omega
    have hmul :
        r * (G.M + 2 * G.m + 1) ≤
          (G.chunks i - 1) * (G.M + 2 * G.m + 1) - (G.M + 2 * G.m + 1) := by
      have hmul1 : (r + 1) * (G.M + 2 * G.m + 1) ≤ (G.chunks i - 1) * (G.M + 2 * G.m + 1) :=
        Nat.mul_le_mul_right _ hle
      rw [add_mul, one_mul] at hmul1
      omega
    have hcm := G.chunks_sub_one_mul_lt hM hn
    have h2 : (G.chunks i - 1) * (G.M + 2 * G.m + 1) =
        (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
    omega
  · have hr_eq : r = G.chunks i - 1 := by omega
    rw [hr_eq]
    have h2 : (G.chunks i - 1) * (G.M + 2 * G.m + 1) =
        (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
    omega

lemma marker_lt_hatLen {i r : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) (hr : r < G.chunks i - 1) :
    G.markerRelPos r < G.hatLen i := by
  rw [markerRelPos_def, hatLen_def]
  have hr1 : r + 1 ≤ G.chunks i - 1 := hr
  have hmul : (r + 1) * (G.M + 2 * G.m + 1) ≤ (G.chunks i - 1) * (G.M + 2 * G.m + 1) :=
    Nat.mul_le_mul_right _ hr1
  have hcm := G.chunks_sub_one_mul_lt hM hn
  have h1 : (r + 1) * (G.M + 2 * G.m + 1) = r * (G.M + 2 * G.m + 1) + G.M + 2 * G.m + 1 := by ring
  have h2 : (G.chunks i - 1) * (G.M + 2 * G.m + 1) =
      (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
  omega

lemma blockStart_add_hatLen_le_blockStart_succ (i j : ℕ) :
    G.blockStart i j + G.hatLen i + G.m ≤ G.blockStart i (j + 1) := by
  rw [blockStart_def, blockStart_def, add_mul, one_mul]; omega

lemma blockStart_add_hatLen_le_levelTime_succ {i j : ℕ} (hj : j < G.N i) :
    G.blockStart i j + G.hatLen i + G.m ≤ G.levelTime (i + 1) := by
  rw [blockStart_def, levelTime_succ]
  have : (j + 1) * (G.hatLen i + G.m) ≤ G.N i * (G.hatLen i + G.m) :=
    Nat.mul_le_mul_right _ hj
  rw [add_mul, one_mul] at this
  omega

lemma two_le_hatLen {i : ℕ} (hM : 1 ≤ G.M) (hn : G.M < G.n i) : 2 ≤ G.hatLen i := by
  have := G.two_le_chunks hM hn
  rw [hatLen_def]
  omega

lemma levelTime_ge {k : ℕ} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) :
    2 * k ≤ G.levelTime k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [levelTime_succ]
    have hhat := G.two_le_hatLen hM (hn k)
    have hNk := hN k
    have : 2 ≤ G.N k * (G.hatLen k + G.m) := by nlinarith
    omega

end MoranSchedule

end Schedule

section FractalProperties

variable {X : Type*} [PseudoMetricSpace X]

lemma cylinderShadowSet_subset_restrictPrefix (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    {k m : ℕ} (h : k ≤ m) (w : G.Prefix m) :
    cylinderShadowSet G f ε y w ⊆ cylinderShadowSet G f ε y (G.restrictPrefix h w) := by
  intro x hx
  rw [mem_cylinderShadowSet_iff] at hx ⊢
  intro i j
  simpa using hx ⟨i.1, lt_of_lt_of_le i.2 h⟩ j

/-- Monotonicity of `moranLevel`: `moranLevel G f ε y` is antitone in `k`. -/
theorem moranLevel_antitone (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) :
    Antitone (moranLevel G f ε y) := by
  intro k m hkm x hx
  rw [mem_moranLevel_iff] at hx ⊢
  obtain ⟨w, hw⟩ := hx
  exact ⟨G.restrictPrefix hkm w,
    closure_mono (cylinderShadowSet_subset_restrictPrefix G f ε y hkm w) hw⟩

/-- Each level set `moranLevel G f ε y k` is closed. -/
theorem isClosed_moranLevel (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) (k : ℕ) :
    IsClosed (moranLevel G f ε y k) := by
  rw [moranLevel_def]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- `moranFractal G f ε y` is closed. -/
theorem isClosed_moranFractal (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X) :
    IsClosed (moranFractal G f ε y) := by
  rw [moranFractal_def]
  exact isClosed_iInter fun k ↦ isClosed_moranLevel G f ε y k

/-- On a compact space, `moranFractal G f ε y` is compact. -/
theorem isCompact_moranFractal [CompactSpace X] (G : MoranSchedule X) (f : X → X) (ε : ℝ)
    (y : X) : IsCompact (moranFractal G f ε y) :=
  (isClosed_moranFractal G f ε y).isCompact

end FractalProperties

end Papers.arxiv_2306_05005
