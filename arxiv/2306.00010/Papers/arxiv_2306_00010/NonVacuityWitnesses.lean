module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.Counterexamples

import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses

Joint intended-domain non-vacuity and joint consistency / repaired Lemma 3 non-vacuity witnesses
for `Papers.arxiv_2306_00010` under standard Lean axioms:
- `joint_intended_domain_nonvacuity`: 2D simplex complex on $\{(-1, -1), (2, -1), (-1, 2)\}$
  inhabiting all intended-domain hypotheses of Lemmas 1–3 (`continuousOn_smnnPhiU`,
  `consistence_argmax_eq`, `optimum_subcomplex_argmax_eq`).
- `joint_consistency_and_optimum_nonvacuity`: 1D witnesses inhabiting all hypotheses (including
  strict subcomplex `K_V < K_VP` and the local homogeneity branch of repaired Lemma 3) of
  `consistence_argmax_eq_of_le` and `optimum_subcomplex_argmax_eq`.

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`): Lemmas 1–3
  (Section 3, lines 454–524).
-/

public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators

/-- **Joint intended-domain non-vacuity witness**: a 2D simplex complex `K` on
$\{(-1, -1), (2, -1), (-1, 2)\}$ with $0 \in \mathrm{int}(|K|)$ and $R = 3$ inhabits all
hypotheses of Lemmas 1–3 (`continuousOn_smnnPhiU`, `consistence_argmax_eq`,
`optimum_subcomplex_argmax_eq`). -/
theorem joint_intended_domain_nonvacuity :
    ∃ (K : SimplicialComplex ℝ (Euc 2)) (ω : Fin 3 → Euc 2),
      K.faces.Finite ∧
      Convex ℝ K.space ∧
      K.space ∈ nhds (0 : Euc 2) ∧
      K.space ⊆ Metric.ball (0 : Euc 2) 3 ∧
      Function.Injective ω ∧
      K.vertices ⊆ Set.range ω ∧
      (0 : Euc 2) ∈ K.space := by
  let u₀ := pt2 (-1) (-1)
  let u₁ := pt2 2 (-1)
  let u₂ := pt2 (-1) 2
  let S : Finset (Euc 2) := {u₀, u₁, u₂}
  let ω : Fin 3 → Euc 2 := ![u₀, u₁, u₂]
  have h01 : u₀ ≠ u₁ := pt2_ne0 (by norm_num)
  have h02 : u₀ ≠ u₂ := pt2_ne1 (by norm_num)
  have h12 : u₁ ≠ u₂ := pt2_ne0 (by norm_num)
  have hinj_ω : Function.Injective ω :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [ω]
  have hS_range : (S : Set (Euc 2)) = Set.range ω := by
    ext v
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp [ω]⟩
  have hindep : AffineIndependent ℝ (Subtype.val : ↥(S : Set (Euc 2)) → Euc 2) :=
    affineIndependent_tri2 (by norm_num [u₀, u₁, u₂, pt2_apply_zero, pt2_apply_one])
  let K := simplexComplex S hindep
  have hspace : K.space = convexHull ℝ (S : Set (Euc 2)) :=
    simplexComplex_space_eq ⟨u₀, by simp [S]⟩ hindep
  have hzero_mem : (0 : Euc 2) ∈ K.space := by
    rw [hspace]
    exact (tri_combo_props h01 h02 h12 (wa := 1 / 3) (wb := 1 / 3) (wc := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by ext i; fin_cases i <;> simp [u₀, u₁, u₂] <;> norm_num)).1
  have hzero_nhds : K.space ∈ nhds (0 : Euc 2) := by
    rw [mem_nhds_iff]
    refine ⟨Metric.ball (0 : Euc 2) (1 / 2), fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 := abs_lt.mp ((PiLp.norm_apply_le x 0).trans_lt hx)
    have hx1 := abs_lt.mp ((PiLp.norm_apply_le x 1).trans_lt hx)
    rw [hspace]
    exact (tri_combo_props h01 h02 h12 (wa := (1 - x 0 - x 1) / 3)
      (wb := (1 + x 0) / 3) (wc := (1 + x 1) / 3) (by linarith) (by linarith) (by linarith)
      (by ring) (by ext i; fin_cases i <;> simp [u₀, u₁, u₂] <;> ring)).1
  have hfaces_fin : K.faces.Finite := S.powerset.finite_toSet.subset fun _ hs ↦
    Finset.mem_powerset.mpr (mem_simplexComplex_faces.mp hs).2
  refine ⟨K, ω, hfaces_fin, hspace ▸ convex_convexHull ℝ _, hzero_nhds, ?_, hinj_ω,
    by rw [simplexComplex_vertices_eq, hS_range], hzero_mem⟩
  intro x hx
  rw [hspace, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖∑ v ∈ S, w v • v‖ ≤ ∑ v ∈ S, ‖w v • v‖ := norm_sum_le _ _
    _ = ∑ v ∈ S, w v * ‖v‖ := Finset.sum_congr rfl fun v hv ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw0 v hv)]
    _ ≤ ∑ v ∈ S, w v * (5 / 2) := Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            · rw [EuclideanSpace.norm_eq]
              simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, u₀, u₁, u₂,
                pt2_apply_zero, pt2_apply_one]
              rw [Real.sqrt_le_left (by norm_num)]; norm_num) (hw0 v hv)
    _ = (∑ v ∈ S, w v) * (5 / 2) := (Finset.sum_mul _ _ _).symm
    _ < 3 := by rw [hw1]; norm_num

private lemma mem_convexHull_pair1d_iff {a b : ℝ} (hab : a < b) {x : Euc 1} :
    x ∈ convexHull ℝ (({pt1 a, pt1 b} : Finset (Euc 1)) : Set (Euc 1)) ↔
      a ≤ x 0 ∧ x 0 ≤ b := by
  have hne : pt1 a ≠ pt1 b := pt1_ne hab.ne
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hwa := hw0 (pt1 a) (by simp)
    have hwb := hw0 (pt1 b) (by simp)
    simp only [Finset.sum_pair hne, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, pt1_apply] at hw1 ⊢
    have hlo : w (pt1 a) * a + w (pt1 b) * b - a = w (pt1 b) * (b - a) := by
      linear_combination a * hw1
    have hhi : b - (w (pt1 a) * a + w (pt1 b) * b) = w (pt1 a) * (b - a) := by
      linear_combination -b * hw1
    constructor <;> linarith [mul_nonneg hwa (sub_nonneg.mpr hab.le),
      mul_nonneg hwb (sub_nonneg.mpr hab.le)]
  · rintro ⟨hax, hxb⟩
    let w : Euc 1 → ℝ := fun v ↦
      if v = pt1 a then (b - x 0) / (b - a) else (x 0 - a) / (b - a)
    refine ⟨w, fun v hv ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [w, ↓reduceIte]; exact div_nonneg (by linarith) (by linarith)
      · rw [Finset.mem_singleton.mp hv']; simp only [w, hne.symm, ↓reduceIte]
        exact div_nonneg (by linarith) (by linarith)
    · rw [Finset.sum_pair hne]; simp only [w, ↓reduceIte, hne.symm]; field_simp; ring
    · ext m; fin_cases m; dsimp
      simp only [Finset.sum_pair hne, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, w, ↓reduceIte, hne.symm, pt1_apply]
      field_simp; ring

private noncomputable def twoEdge1d (a b c : ℝ) (hab : a < b) (hbc : b < c) :
    SimplicialComplex ℝ (Euc 1) :=
  have hne₁ : pt1 a ≠ pt1 b := pt1_ne hab.ne
  have hne₂ : pt1 b ≠ pt1 c := pt1_ne hbc.ne
  have hind₁ := affineIndependent_pair hne₁
  have hind₂ := affineIndependent_pair hne₂
  SimplicialComplex.ofErase
    (faces := {s : Finset (Euc 1) | s ⊆ {pt1 a, pt1 b} ∨ s ⊆ {pt1 b, pt1 c}})
    (indep := fun _ h ↦ h.elim (fun hs ↦ hind₁.mono (Finset.coe_subset.mpr hs))
      (fun hs ↦ hind₂.mono (Finset.coe_subset.mpr hs)))
    (down_closed := show IsLowerSet
        {s : Finset (Euc 1) | s ⊆ {pt1 a, pt1 b} ∨ s ⊆ {pt1 b, pt1 c}} from
      fun _ _ hts h ↦ h.elim (fun hs ↦ Or.inl (hts.trans hs)) (fun hs ↦ Or.inr (hts.trans hs)))
    (inter_subset_convexHull := by
      have hcross : ∀ {s t : Finset (Euc 1)}, s ⊆ {pt1 a, pt1 b} → t ⊆ {pt1 b, pt1 c} →
          ∀ {x : Euc 1}, x ∈ convexHull ℝ (s : Set (Euc 1)) →
          x ∈ convexHull ℝ (t : Set (Euc 1)) →
          x ∈ convexHull ℝ ((s ∩ t : Finset (Euc 1)) : Set (Euc 1)) := by
        intro s t hs ht x hxs hxt
        have hx1 := (mem_convexHull_pair1d_iff hab).mp
          (convexHull_mono (Finset.coe_subset.mpr hs) hxs)
        have hx2 := (mem_convexHull_pair1d_iff hbc).mp
          (convexHull_mono (Finset.coe_subset.mpr ht) hxt)
        have hxb : x = pt1 b := by ext m; fin_cases m; simp; linarith
        subst hxb
        have hmem_s : pt1 b ∈ s := by
          rcases subset_pair_cases (convexHull_nonempty_iff.mp ⟨pt1 b, hxs⟩) hs with
            h | h | h <;> rw [h] at hxs ⊢ <;>
            [exact absurd (by simpa using hxs : pt1 b = pt1 a) hne₁.symm; simp; simp]
        have hmem_t : pt1 b ∈ t := by
          rcases subset_pair_cases (convexHull_nonempty_iff.mp ⟨pt1 b, hxt⟩) ht with
            h | h | h <;> rw [h] at hxt ⊢ <;>
            [simp; exact absurd (by simpa using hxt : pt1 b = pt1 c) hne₂; simp]
        exact subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hmem_s, hmem_t⟩)
      rintro s (hs | hs) t (ht | ht) x ⟨hxs, hxt⟩
      · have hci := (hind₁.mono
          (Finset.coe_subset.mpr (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right
        rw [hci]; exact ⟨hxs, hxt⟩
      · rw [← Finset.coe_inter]; exact hcross hs ht hxs hxt
      · rw [← Finset.coe_inter, Finset.inter_comm]; exact hcross ht hs hxt hxs
      · have hci := (hind₂.mono
          (Finset.coe_subset.mpr (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right
        rw [hci]; exact ⟨hxs, hxt⟩)

private lemma mem_twoEdge1d_faces {a b c : ℝ} (hab : a < b) (hbc : b < c) {s : Finset (Euc 1)} :
    s ∈ (twoEdge1d a b c hab hbc).faces ↔
      (s ⊆ {pt1 a, pt1 b} ∨ s ⊆ {pt1 b, pt1 c}) ∧ s.Nonempty := by
  dsimp only [twoEdge1d]
  rw [SimplicialComplex.ofErase_faces]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]

private lemma twoEdge1d_space_eq {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (twoEdge1d a b c hab hbc).space = {x : Euc 1 | a ≤ x 0 ∧ x 0 ≤ c} := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨hax, hxc⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    rcases (mem_twoEdge1d_faces hab hbc).mp hs |>.1 with hs₁ | hs₂
    · have h := (mem_convexHull_pair1d_iff hab).mp
        (convexHull_mono (Finset.coe_subset.mpr hs₁) hxs)
      exact ⟨h.1, h.2.trans hbc.le⟩
    · have h := (mem_convexHull_pair1d_iff hbc).mp
        (convexHull_mono (Finset.coe_subset.mpr hs₂) hxs)
      exact ⟨hab.le.trans h.1, h.2⟩
  · by_cases hxb : x 0 ≤ b
    · exact SimplicialComplex.convexHull_subset_space
        ((mem_twoEdge1d_faces hab hbc).mpr
          ⟨Or.inl Finset.Subset.rfl, Finset.insert_nonempty _ _⟩)
        ((mem_convexHull_pair1d_iff hab).mpr ⟨hax, hxb⟩)
    · push Not at hxb
      exact SimplicialComplex.convexHull_subset_space
        ((mem_twoEdge1d_faces hab hbc).mpr
          ⟨Or.inr Finset.Subset.rfl, Finset.insert_nonempty _ _⟩)
        ((mem_convexHull_pair1d_iff hbc).mpr ⟨hxb.le, hxc⟩)

private lemma pair1d_simplex_props {a b R : ℝ} (ha : a < 0) (hb : 0 < b)
    (hRa : -a < R) (hRb : b < R)
    (hind : AffineIndependent ℝ
      (Subtype.val : ↥(({pt1 a, pt1 b} : Finset (Euc 1)) : Set (Euc 1)) → Euc 1)) :
    let K := simplexComplex {pt1 a, pt1 b} hind
    let ω : Fin 2 → Euc 1 := ![pt1 a, pt1 b]
    K.faces.Finite ∧ Convex ℝ K.space ∧ K.space ∈ nhds (0 : Euc 1) ∧ 0 < R ∧
      K.space ⊆ Metric.ball (0 : Euc 1) R ∧ Function.Injective ω ∧
      K.vertices ⊆ Set.range ω ∧ (0 : Euc 1) ∈ K.space ∧
      K.space = {x : Euc 1 | a ≤ x 0 ∧ x 0 ≤ b} := by
  intro K ω
  have hfin : K.faces.Finite :=
    ({pt1 a, pt1 b} : Finset (Euc 1)).powerset.finite_toSet.subset
      fun _ hs ↦ Finset.mem_powerset.mpr (mem_simplexComplex_faces.mp hs).2
  have hspace : K.space = {x : Euc 1 | a ≤ x 0 ∧ x 0 ≤ b} := by
    rw [simplexComplex_space_eq (Finset.insert_nonempty _ _) hind]
    ext x; exact mem_convexHull_pair1d_iff (by linarith)
  have hconv : Convex ℝ K.space := by
    rw [hspace]; intro x hx y hy c d _ _ _
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hzero : K.space ∈ nhds (0 : Euc 1) := by
    rw [mem_nhds_iff]
    refine ⟨Metric.ball (0 : Euc 1) (min (-a) b), fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min (neg_pos.mpr ha) hb)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 := abs_lt.mp ((PiLp.norm_apply_le x 0).trans_lt hx)
    rw [hspace]
    exact ⟨by linarith [min_le_left (-a) b, h0.1], by linarith [min_le_right (-a) b, h0.2]⟩
  have hball : K.space ⊆ Metric.ball (0 : Euc 1) R := fun x hx ↦ by
    rw [hspace] at hx; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one, Fin.isValue, Real.sqrt_sq_eq_abs]
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinj : Function.Injective ω := fun i j hij ↦ by
    have hne : pt1 a ≠ pt1 b := pt1_ne (by linarith)
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hvert : K.vertices ⊆ Set.range ω := by
    rw [simplexComplex_vertices_eq]
    intro v hv
    rcases (by simpa using hv : v = pt1 a ∨
      v = pt1 b) with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  exact ⟨hfin, hconv, hzero, by linarith, hball, hinj, hvert, by rw [hspace]; exact ⟨ha.le, hb.le⟩,
    hspace⟩

private noncomputable def chainEdge {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) : Finset (Euc 1) :=
  {pt1 (p i.castSucc), pt1 (p i.succ)}

private lemma mem_convexHull_chainEdge {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {i : Fin N} {s : Finset (Euc 1)} (hs : s ⊆ chainEdge p i) {x : Euc 1}
    (hx : x ∈ convexHull ℝ (s : Set (Euc 1))) :
    p i.castSucc ≤ x 0 ∧ x 0 ≤ p i.succ :=
  (mem_convexHull_pair1d_iff (hp (Fin.castSucc_lt_succ (i := i)))).mp
    (convexHull_mono (Finset.coe_subset.mpr hs) hx)

private lemma mem_of_mem_convexHull_chainEdge {N : ℕ} {p : Fin (N + 1) → ℝ}
    {i : Fin N} {s : Finset (Euc 1)} (hs : s ⊆ chainEdge p i) {x : Euc 1}
    (hx : x ∈ convexHull ℝ (s : Set (Euc 1)))
    (hx_eq : x = pt1 (p i.castSucc) ∨ x = pt1 (p i.succ)) :
    x ∈ s := by
  rcases subset_pair_cases (convexHull_nonempty_iff.mp ⟨x, hx⟩) hs with
    h | h | h <;> rw [h] at hx ⊢
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx; subst hx; simp
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx; subst hx; simp
  · rcases hx_eq with rfl | rfl <;> simp

private noncomputable def chain1d {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : StrictMono p) :
    SimplicialComplex ℝ (Euc 1) :=
  SimplicialComplex.ofErase
    (faces := {s : Finset (Euc 1) | ∃ i : Fin N, s ⊆ chainEdge p i})
    (indep := fun _ ⟨i, hs⟩ ↦
      (affineIndependent_pair (pt1_ne (hp (Fin.castSucc_lt_succ (i := i))).ne)).mono
        (Finset.coe_subset.mpr hs))
    (down_closed := show IsLowerSet {s : Finset (Euc 1) | ∃ i : Fin N, s ⊆ chainEdge p i} from
      fun _ _ hts ⟨i, hs⟩ ↦ ⟨i, hts.trans hs⟩)
    (inter_subset_convexHull := by
      have hcross : ∀ {i j : Fin N}, i.1 < j.1 → ∀ {s t : Finset (Euc 1)},
          s ⊆ chainEdge p i → t ⊆ chainEdge p j → ∀ {x : Euc 1},
          x ∈ convexHull ℝ (s : Set (Euc 1)) → x ∈ convexHull ℝ (t : Set (Euc 1)) →
          x ∈ convexHull ℝ ((s ∩ t : Finset (Euc 1)) : Set (Euc 1)) := by
        intro i j hij s t hs ht x hxs hxt
        have hxi := mem_convexHull_chainEdge hp hs hxs
        have hxj := mem_convexHull_chainEdge hp ht hxt
        have hle_idx : i.succ ≤ j.castSucc := Fin.le_def.mpr (by simp; omega)
        have hle_p : p i.succ ≤ p j.castSucc := hp.monotone hle_idx
        have hxeq : p i.succ = p j.castSucc := by linarith
        have hx_pt : x = pt1 (p i.succ) := by
          ext m; fin_cases m; simp only [pt1_apply, Fin.zero_eta]; linarith
        have hx_pt' : x = pt1 (p j.castSucc) := by
          rw [hx_pt, hxeq]
        exact subset_convexHull ℝ _ (Finset.mem_inter.mpr
          ⟨mem_of_mem_convexHull_chainEdge hs hxs (Or.inr hx_pt),
           mem_of_mem_convexHull_chainEdge ht hxt (Or.inl hx_pt')⟩)
      rintro s ⟨i, hs⟩ t ⟨j, ht⟩ x ⟨hxs, hxt⟩
      rcases lt_trichotomy i.1 j.1 with hij | hij | hij
      · rw [← Finset.coe_inter]; exact hcross hij hs ht hxs hxt
      · have hij' : i = j := Fin.ext hij; subst hij'
        have hind := affineIndependent_pair (pt1_ne (hp (Fin.castSucc_lt_succ (i := i))).ne)
        have hci := (hind.mono
          (Finset.coe_subset.mpr (Finset.union_subset hs ht))).convexHull_inter
          Finset.subset_union_left Finset.subset_union_right
        rw [hci]; exact ⟨hxs, hxt⟩
      · rw [← Finset.coe_inter, Finset.inter_comm]; exact hcross hij ht hs hxt hxs)

private lemma mem_chain1d_faces {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {s : Finset (Euc 1)} :
    s ∈ (chain1d p hp).faces ↔ (∃ i : Fin N, s ⊆ chainEdge p i) ∧ s.Nonempty := by
  dsimp only [chain1d]
  rw [SimplicialComplex.ofErase_faces]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]

/-- **Joint consistency (`consistence_argmax_eq_of_le`) and repaired Lemma 3
(`optimum_subcomplex_argmax_eq`) non-vacuity witness**: witnesses (1) a strict subcomplex
`K_V < K_VP` with nonempty `Poly₁` and non-constant labels for `consistence_argmax_eq_of_le`, and
(2) `U ⊂ V₂`, nonempty `Poly₂`, non-constant `label₂` on `V₂`, `K_U ≠ K_VP₂`,
`K_U.space ⊆ K_VP₂.space`, and `σ ∈ K_U.faces \ K_VP₂.faces` triggering the second disjunct of
`hlocal` in `optimum_subcomplex_argmax_eq`. -/
theorem joint_consistency_and_optimum_nonvacuity :
    (∃ (K_V K_VP : SimplicialComplex ℝ (Euc 1)) (R₁ : ℝ) (ω₁ : Fin 2 → Euc 1)
        (Poly₁ : Finset (Euc 1)) (label₁ : Euc 1 → Fin 2),
      K_V.faces.Finite ∧ Convex ℝ K_V.space ∧ K_V.space ∈ nhds (0 : Euc 1) ∧ 0 < R₁ ∧
      K_V.space ⊆ Metric.ball (0 : Euc 1) R₁ ∧
      Function.Injective ω₁ ∧ K_V.vertices ⊆ Set.range ω₁ ∧
      K_V < K_VP ∧ Poly₁.Nonempty ∧
      K_VP.vertices ⊆ ((Finset.univ.image ω₁ ∪ Poly₁ : Finset (Euc 1)) : Set (Euc 1)) ∧
      (0 : Euc 1) ∈ K_V.space ∧ label₁ (ω₁ 0) ≠ label₁ (ω₁ 1) ∧
      argmaxSet (smnnPhiU K_V R₁ ω₁ (smnnWeightMatrix ω₁ (fun u ↦ oneHotVec (label₁ u))) 0) =
        {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
          simplicialMap K_VP (Finset.univ.image ω₁ ∪ Poly₁)
            (classificationVertexMap (Finset.univ.image ω₁) label₁) 0 h)}) ∧
    (∃ (K_U K_VP₂ : SimplicialComplex ℝ (Euc 1)) (R₂ : ℝ) (ωU : Fin 2 → Euc 1)
        (V₂ Poly₂ : Finset (Euc 1)) (label₂ : Euc 1 → Fin 2),
      K_U.faces.Finite ∧ Convex ℝ K_U.space ∧ K_U.space ∈ nhds (0 : Euc 1) ∧ 0 < R₂ ∧
      K_U.space ⊆ Metric.ball (0 : Euc 1) R₂ ∧
      Function.Injective ωU ∧ K_U.vertices ⊆ Set.range ωU ∧
      (Finset.univ.image ωU : Finset (Euc 1)) ⊂ V₂ ∧ Poly₂.Nonempty ∧
      (∃ v₁ ∈ V₂, ∃ v₂ ∈ V₂, label₂ v₁ ≠ label₂ v₂) ∧
      K_VP₂.vertices ⊆ (V₂ ∪ Poly₂ : Set (Euc 1)) ∧
      K_U ≠ K_VP₂ ∧ K_U.space ⊆ K_VP₂.space ∧
      (∃ σ ∈ K_U.faces, σ ∉ K_VP₂.faces) ∧
      (∀ σ ∈ K_U.faces,
        σ ∈ K_VP₂.faces ∨
          ∃ c : Fin 2, (∀ u ∈ σ, label₂ u = c) ∧
            ∀ τ ∈ K_VP₂.faces,
              (convexHull ℝ (τ : Set (Euc 1)) ∩ convexHull ℝ (σ : Set (Euc 1))).Nonempty →
                τ ⊆ V₂ ∧ ∀ v ∈ τ, label₂ v = c) ∧
      (0 : Euc 1) ∈ K_U.space ∧
      argmaxSet (smnnPhiU K_U R₂ ωU (smnnWeightMatrix ωU (fun u ↦ oneHotVec (label₂ u))) 0) =
        {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
          simplicialMap K_VP₂ (V₂ ∪ Poly₂)
            (classificationVertexMap V₂ label₂) 0 h)}) := by
  refine ⟨?_, ?_⟩
  · have hind1 := affineIndependent_pair (pt1_ne (by norm_num : (-1 : ℝ) ≠ 1))
    let K_V := simplexComplex {pt1 (-1), pt1 1} hind1
    let K_VP := twoEdge1d (-1) 1 3 (by norm_num) (by norm_num)
    let ω₁ : Fin 2 → Euc 1 := ![pt1 (-1), pt1 1]
    let Poly₁ : Finset (Euc 1) := {pt1 3}
    let label₁ : Euc 1 → Fin 2 := fun z ↦ if z 0 ≤ 0 then 0 else 1
    obtain ⟨hfin, hconv, hzero, hR, hball, hinj, hvert, h0_mem, _⟩ :=
      pair1d_simplex_props (R := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hind1
    have hle : K_V ≤ K_VP := fun s hs ↦
      (mem_twoEdge1d_faces (by norm_num) (by norm_num)).mpr
        ⟨Or.inl (mem_simplexComplex_faces.mp hs).2, (mem_simplexComplex_faces.mp hs).1⟩
    have hlt : K_V < K_VP := lt_iff_le_not_ge.mpr ⟨hle, fun hge ↦ by
      have hsub := (mem_simplexComplex_faces.mp (hge ((mem_twoEdge1d_faces (by norm_num)
        (by norm_num)).mpr ⟨Or.inr Finset.Subset.rfl, Finset.insert_nonempty _ _⟩))).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with h | h <;> exact absurd h (pt1_ne (by norm_num))⟩
    have hKVP_vert : K_VP.vertices ⊆ ((Finset.univ.image ω₁ ∪ Poly₁ : Finset (Euc 1)) :
        Set (Euc 1)) := fun v hv ↦ by
      simp only [Poly₁, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
      rcases (mem_twoEdge1d_faces (by norm_num) (by norm_num)).mp hv |>.1 with h | h <;>
        [rcases (by simpa using h (Finset.mem_singleton_self v) :
            v = pt1 (-1) ∨ v = pt1 1) with rfl | rfl;
         rcases (by simpa using h (Finset.mem_singleton_self v) :
            v = pt1 1 ∨ v = pt1 3) with rfl | rfl] <;>
        [exact Or.inl ⟨0, rfl⟩; exact Or.inl ⟨1, rfl⟩; exact Or.inl ⟨1, rfl⟩; exact Or.inr rfl]
    exact ⟨K_V, K_VP, 2, ω₁, Poly₁, label₁, hfin, hconv, hzero, hR, hball, hinj, hvert,
      hlt, Finset.singleton_nonempty _, hKVP_vert, h0_mem, by simp [label₁, ω₁]; norm_num,
      consistence_argmax_eq_of_le K_V K_VP 2 ω₁ hinj hvert hle Poly₁ label₁ h0_mem⟩
  · let pts : Fin 6 → ℝ := ![-2, 0, 2, 3, 4, 5]
    have hpts : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> norm_num [pts]
    let K_VP₂ := chain1d pts hpts
    let ωU : Fin 2 → Euc 1 := ![pt1 (-2), pt1 2]
    let V₂ : Finset (Euc 1) := {pt1 (-2), pt1 0, pt1 2, pt1 3, pt1 4}
    let Poly₂ : Finset (Euc 1) := {pt1 5}
    let label₂ : Euc 1 → Fin 2 := fun z ↦ if z 0 ≤ 3 then 0 else 1
    let hindU := affineIndependent_pair (pt1_ne (by norm_num : (-2 : ℝ) ≠ 2))
    let K_U := simplexComplex {pt1 (-2), pt1 2} hindU
    obtain ⟨hfin, hconv, hzero, hR, hball, hinjU, hKU_vert, h0_mem, hKU_space⟩ :=
      pair1d_simplex_props (R := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hindU
    have hUV_ssub : (Finset.univ.image ωU : Finset (Euc 1)) ⊂ V₂ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; fin_cases i <;> simp [ωU, V₂], fun heq ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heq.symm ▸ by simp [V₂] :
          pt1 0 ∈ Finset.univ.image ωU)
        fin_cases i <;> exact absurd hi (pt1_ne (by norm_num))⟩
    have hUV_set : (Finset.univ.image ωU : Set (Euc 1)) ⊆ (V₂ : Set (Euc 1)) :=
      Finset.coe_subset.mpr hUV_ssub.subset
    have hKVP_vert : K_VP₂.vertices ⊆ (V₂ ∪ Poly₂ : Set (Euc 1)) := fun v hv ↦ by
      obtain ⟨⟨i, hi⟩, _⟩ := (mem_chain1d_faces hpts).mp hv
      have hmem := hi (Finset.mem_singleton_self v)
      simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hmem
      fin_cases i <;> rcases hmem with rfl | rfl <;> simp [pts, V₂, Poly₂]
    have hspace_sub : K_U.space ⊆ K_VP₂.space := fun x hx ↦ by
      rw [hKU_space] at hx
      by_cases hx0 : x 0 ≤ 0
      · refine SimplicialComplex.convexHull_subset_space
          ((mem_chain1d_faces hpts).mpr ⟨⟨0, Finset.Subset.rfl⟩, Finset.insert_nonempty _ _⟩)
          ?_
        simpa [chainEdge, pts] using
          (mem_convexHull_pair1d_iff (by norm_num : (-2 : ℝ) < 0)).mpr ⟨hx.1, hx0⟩
      · push Not at hx0
        refine SimplicialComplex.convexHull_subset_space
          ((mem_chain1d_faces hpts).mpr ⟨⟨1, Finset.Subset.rfl⟩, Finset.insert_nonempty _ _⟩)
          ?_
        simpa [chainEdge, pts] using
          (mem_convexHull_pair1d_iff (by norm_num : (0 : ℝ) < 2)).mpr ⟨hx0.le, hx.2⟩
    have hnonface : ({pt1 (-2), pt1 2} : Finset (Euc 1)) ∈ K_U.faces ∧
        ({pt1 (-2), pt1 2} : Finset (Euc 1)) ∉ K_VP₂.faces := by
      refine ⟨mem_simplexComplex_faces.mpr ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩,
        fun hmem ↦ ?_⟩
      obtain ⟨⟨i, hi⟩, _⟩ := (mem_chain1d_faces hpts).mp hmem
      have h0 := hi (Finset.mem_insert_self _ _)
      have h1 := hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      fin_cases i
      · rcases h1 with h1 | h1 <;>
          have h1' := congr_arg (fun z : Euc 1 ↦ z 0) h1 <;> norm_num [pts, pt1_apply] at h1'
      · rcases h0 with h0 | h0 <;>
          have h0' := congr_arg (fun z : Euc 1 ↦ z 0) h0 <;> norm_num [pts, pt1_apply] at h0'
      · rcases h0 with h0 | h0 <;>
          have h0' := congr_arg (fun z : Euc 1 ↦ z 0) h0 <;> norm_num [pts, pt1_apply] at h0'
      · rcases h0 with h0 | h0 <;>
          have h0' := congr_arg (fun z : Euc 1 ↦ z 0) h0 <;> norm_num [pts, pt1_apply] at h0'
      · rcases h0 with h0 | h0 <;>
          have h0' := congr_arg (fun z : Euc 1 ↦ z 0) h0 <;> norm_num [pts, pt1_apply] at h0'
    have hne_K : K_U ≠ K_VP₂ := fun heq ↦ hnonface.2 (heq ▸ hnonface.1)
    have hlocal : ∀ σ ∈ K_U.faces, σ ∈ K_VP₂.faces ∨
        ∃ c : Fin 2, (∀ u ∈ σ, label₂ u = c) ∧
          ∀ τ ∈ K_VP₂.faces,
            (convexHull ℝ (τ : Set (Euc 1)) ∩ convexHull ℝ (σ : Set (Euc 1))).Nonempty →
              τ ⊆ V₂ ∧ ∀ v ∈ τ, label₂ v = c := by
      intro σ hσ
      refine Or.inr ⟨0, fun u hu ↦ ?_, fun τ hτ ⟨y, hyτ, hyσ⟩ ↦ ?_⟩
      · have hu_mem := (mem_simplexComplex_faces.mp hσ).2 hu
        rcases Finset.mem_insert.mp hu_mem with rfl | hu'
        · norm_num [label₂, pt1_apply]
        · rw [Finset.mem_singleton.mp hu']; norm_num [label₂, pt1_apply]
      · have hyσ_b : y 0 ≤ 2 := by
          have hy' := convexHull_mono
            (Finset.coe_subset.mpr (mem_simplexComplex_faces.mp hσ).2) hyσ
          exact ((mem_convexHull_pair1d_iff (by norm_num : (-2 : ℝ) < 2)).mp hy').2
        obtain ⟨⟨i, hi⟩, _⟩ := (mem_chain1d_faces hpts).mp hτ
        have hyτ_b := (mem_convexHull_chainEdge hpts hi hyτ).1
        have hi_lt3 : i.1 < 3 := by
          fin_cases i
          · decide
          · decide
          · decide
          · exfalso; norm_num [pts] at hyτ_b; linarith
          · exfalso; norm_num [pts] at hyτ_b; linarith
        have hi_sub : chainEdge pts i ⊆ V₂ := by
          fin_cases i
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> simp [pts, V₂]
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> simp [pts, V₂]
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> simp [pts, V₂]
          · exact absurd hi_lt3 (by decide)
          · exact absurd hi_lt3 (by decide)
        have hi_lab : ∀ v ∈ chainEdge pts i, label₂ v = 0 := by
          fin_cases i
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> norm_num [pts, label₂, pt1_apply]
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> norm_num [pts, label₂, pt1_apply]
          · intro v hv
            simp only [chainEdge, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> norm_num [pts, label₂, pt1_apply]
          · exact absurd hi_lt3 (by decide)
          · exact absurd hi_lt3 (by decide)
        exact ⟨hi.trans hi_sub, fun v hv ↦ hi_lab v (hi hv)⟩
    have hlab_ne : ∃ v₁ ∈ V₂, ∃ v₂ ∈ V₂, label₂ v₁ ≠ label₂ v₂ :=
      ⟨pt1 0, by simp [V₂], pt1 4, by simp [V₂], by norm_num [label₂, pt1_apply]⟩
    exact ⟨K_U, K_VP₂, 3, ωU, V₂, Poly₂, label₂, hfin, hconv, hzero, hR, hball,
      hinjU, hKU_vert, hUV_ssub, Finset.singleton_nonempty _, hlab_ne, hKVP_vert, hne_K,
      hspace_sub, ⟨_, hnonface⟩, hlocal, h0_mem,
      optimum_subcomplex_argmax_eq K_U K_VP₂ 3 ωU hinjU hKU_vert V₂ Poly₂ hUV_set hKVP_vert
        hspace_sub label₂ hlocal h0_mem⟩

end Papers.arxiv_2306_00010
