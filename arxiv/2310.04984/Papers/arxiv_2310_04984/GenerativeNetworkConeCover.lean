module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v2), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04984.GenerativeNetwork
public import Papers.arxiv_2310_04984.PiecewiseLinearExpansion

import PaperLib.Probability.RandomMatrix.SubspaceSensing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cone Decompositions and Subspace Coverings for ReLU Networks

Formalizes finitely generated convex-cone decompositions of ReLU network ranges, open-chamber
induction for the cone-count bound, subspace coverings of $\Delta(\range(G) - \range(G))$,
closedness and metric projection existence for $\range(G)$, and concrete network witnesses.

## Main declarations

- `Papers.arxiv_2310_04984.GenerativeNetwork.exists_cone_cover` and
  `Papers.arxiv_2310_04984.GenerativeNetwork.log_cone_count_le`: decomposition of
  $\range(G)$ into nonempty closed convex cones of dimension at most $k$ and logarithmic count
  bound.
- `Papers.arxiv_2310_04984.GenerativeNetwork.exists_subspace_cover_expansion` and
  `Papers.arxiv_2310_04984.GenerativeNetwork.exists_subspace_cover_expansion_undersampled`:
  finite-subspace covering bounds for $\Delta(\range(G) - \range(G))$.
- `Papers.arxiv_2310_04984.GenerativeNetwork.isClosed_rangeCone` and
  `Papers.arxiv_2310_04984.GenerativeNetwork.exists_metricProj_rangeCone`: closedness of
  $\range(G)$ and existence of metric projections onto $\range(G)$.
- `Papers.arxiv_2310_04984.exampleGenerativeNetwork` and
  `Papers.arxiv_2310_04984.not_log_cone_count_le_undersampled_at_k_eq_n`: concrete `(2, 2, 4)`
  network witness and sharpness counterexample at $k = n, d = 2$.

## Source correspondence

- `supp.tex`: Lemma 2 (`supp.tex:74-83`) and surrounding discussion.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_04984

variable {k d n : ℕ}

private lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-! ### 3. Finitely generated cones, open-chamber induction, and cone count bound -/

section ConeDecomposition

private def coneHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Finset E) : Set E :=
  {x | ∃ c : E → ℝ, (∀ g ∈ G, 0 ≤ c g) ∧ x = ∑ g ∈ G, c g • g}

private lemma zero_mem_coneHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Finset E) :
    (0 : E) ∈ coneHull G :=
  ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩

private lemma coneHull_add {E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Finset E)
    {x y : E} (hx : x ∈ coneHull G) (hy : y ∈ coneHull G) :
    x + y ∈ coneHull G := by
  obtain ⟨c₁, hc₁, rfl⟩ := hx
  obtain ⟨c₂, hc₂, rfl⟩ := hy
  refine ⟨fun g ↦ c₁ g + c₂ g, fun g hg ↦ add_nonneg (hc₁ g hg) (hc₂ g hg), ?_⟩
  simp_rw [add_smul, Finset.sum_add_distrib]

private lemma coneHull_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Finset E)
    {a : ℝ} (ha : 0 ≤ a) {x : E} (hx : x ∈ coneHull G) :
    a • x ∈ coneHull G := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun g ↦ a * c g, fun g hg ↦ mul_nonneg ha (hc g hg), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ smul_smul a (c g) g

private lemma sum_mem_coneHull_of_subset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Finset E) {ι : Type*} (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, v i ∈ coneHull G)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i • v i) ∈ coneHull G := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_coneHull G
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coneHull_add G
      (coneHull_smul G (hc a (Finset.mem_insert_self a s)) (hv a (Finset.mem_insert_self a s)))
      (ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)))

private lemma mem_coneHull_self {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Finset E} {g : E} (hg : g ∈ G) :
    g ∈ coneHull G := by
  classical
  refine ⟨fun x ↦ if x = g then 1 else 0, fun x _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single g]
  · simp
  · intro x _ hxg
    simp [hxg]
  · intro hnot
    exact absurd hg hnot

private lemma map_coneHull {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [DecidableEq F] (T : E →ₗ[ℝ] F) (G : Finset E) :
    T '' coneHull G = coneHull (G.image T) := by
  classical
  ext y
  constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    rw [map_sum]
    simp_rw [map_smul]
    exact sum_mem_coneHull_of_subset (G.image T) G (fun g ↦ T g)
      (fun g hg ↦ mem_coneHull_self (Finset.mem_image_of_mem T hg)) c hc
  · rintro ⟨d, hd, rfl⟩
    have hsub : ∀ h ∈ G.image T, h ∈ T '' coneHull G := by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨g, mem_coneHull_self hg, rfl⟩
    choose pre hpre_mem hpre_eq using hsub
    refine ⟨∑ h ∈ G.image T, if hh : h ∈ G.image T then d h • pre h hh else 0, ?_, ?_⟩
    · have hsum_smul :
          (∑ h ∈ G.image T, if hh : h ∈ G.image T then d h • pre h hh else 0) =
          ∑ h ∈ G.image T, d h • (if hh : h ∈ G.image T then pre h hh else 0) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        simp [hh]
      rw [hsum_smul]
      exact sum_mem_coneHull_of_subset G (G.image T)
        (fun h ↦ if hh : h ∈ G.image T then pre h hh else 0)
        (fun h hh ↦ by simpa [hh] using hpre_mem h hh) d hd
    · rw [map_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      simp [hh, hpre_eq h hh]

private lemma coneHull_univ_fin (m : ℕ) :
    ∃ G : Finset (Fin m → ℝ), (Set.univ : Set (Fin m → ℝ)) = coneHull G := by
  classical
  let ePos : Fin m → (Fin m → ℝ) := fun i ↦ Pi.single i 1
  let eNeg : Fin m → (Fin m → ℝ) := fun i ↦ -Pi.single i 1
  let G : Finset (Fin m → ℝ) := Finset.univ.image ePos ∪ Finset.univ.image eNeg
  refine ⟨G, (Set.eq_univ_iff_forall.mpr fun x ↦ ?_).symm⟩
  have hx : x = ∑ i : Fin m, x i • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨c, hc, hceq⟩ := sum_mem_coneHull_of_subset G Finset.univ
    (fun i ↦ if 0 ≤ x i then ePos i else eNeg i)
    (fun i _ ↦ by
      split_ifs
      · exact mem_coneHull_self
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact mem_coneHull_self
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun i ↦ if 0 ≤ x i then x i else -x i)
    (fun i _ ↦ by split_ifs with h <;> linarith)
  refine ⟨c, hc, hx.trans (Eq.trans ?_ hceq)⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rfl
  · simp [eNeg, smul_neg, neg_smul]

private lemma coneHull_inter_halfspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Finset E) (φ : E →ₗ[ℝ] ℝ) :
    ∃ G' : Finset E, coneHull G ∩ {x | 0 ≤ φ x} = coneHull G' := by
  classical
  let Gp : Finset E := G.filter fun g ↦ 0 < φ g
  let Gz : Finset E := G.filter fun g ↦ φ g = 0
  let Gn : Finset E := G.filter fun g ↦ φ g < 0
  let w : E × E → E := fun p ↦ φ p.1 • p.2 - φ p.2 • p.1
  let G' : Finset E := Gp ∪ Gz ∪ (Gp ×ˢ Gn).image w
  refine ⟨G', le_antisymm ?_ ?_⟩
  · rintro x ⟨⟨c, hc, rfl⟩, hxφ⟩
    let xp : E := ∑ u ∈ Gp, c u • u
    let xz : E := ∑ z ∈ Gz, c z • z
    let xn : E := ∑ v ∈ Gn, c v • v
    have hx_decomp : (∑ g ∈ G, c g • g) = xp + xz + xn := by
      dsimp only [xp, xz, xn, Gp, Gz, Gn]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rcases lt_trichotomy (φ g) 0 with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    let P : ℝ := ∑ u ∈ Gp, c u * φ u
    let N : ℝ := ∑ v ∈ Gn, c v * (-φ v)
    have hP_eq : φ xp = P := by
      simp [xp, P, map_sum, map_smul, smul_eq_mul]
    have hZ_eq : φ xz = 0 := by
      dsimp only [xz]
      rw [map_sum]
      exact Finset.sum_eq_zero fun z hz ↦ by
        rw [map_smul, smul_eq_mul, (Finset.mem_filter.mp hz).2, mul_zero]
    have hN_eq : φ xn = -N := by
      dsimp only [xn, N]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun u hu ↦
      mul_nonneg (hc u (Finset.mem_filter.mp hu).1) (le_of_lt (Finset.mem_filter.mp hu).2)
    have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun v hv ↦
      mul_nonneg (hc v (Finset.mem_filter.mp hv).1) (by linarith [(Finset.mem_filter.mp hv).2])
    have hNP : N ≤ P := by
      have hxφ' : 0 ≤ φ (∑ g ∈ G, c g • g) := hxφ
      rw [hx_decomp, map_add, map_add, hP_eq, hZ_eq, hN_eq] at hxφ'
      linarith
    have hxp_mem : xp ∈ coneHull G' :=
      sum_mem_coneHull_of_subset G' Gp (fun u ↦ u)
        (fun u hu ↦ mem_coneHull_self (Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
        c (fun u hu ↦ hc u (Finset.mem_filter.mp hu).1)
    have hxz_mem : xz ∈ coneHull G' :=
      sum_mem_coneHull_of_subset G' Gz (fun z ↦ z)
        (fun z hz ↦ mem_coneHull_self (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
        c (fun z hz ↦ hc z (Finset.mem_filter.mp hz).1)
    rw [hx_decomp]
    by_cases hN0 : N = 0
    · have hxn0 : xn = 0 := by
        dsimp only [xn]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hterm0 : c v * (-φ v) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
          mul_nonneg (hc q (Finset.mem_filter.mp hq).1)
            (by linarith [(Finset.mem_filter.mp hq).2])).mp hN0 v hv
        have hcv0 : c v = 0 := (mul_eq_zero.mp hterm0).resolve_right
          (by linarith [(Finset.mem_filter.mp hv).2])
        rw [hcv0, zero_smul]
      rw [hxn0, add_zero]
      exact coneHull_add G' hxp_mem hxz_mem
    · have hN_pos : 0 < N := lt_of_le_of_ne hN_nonneg (Ne.symm hN0)
      have hP_pos : 0 < P := lt_of_lt_of_le hN_pos hNP
      have hcross_eq :
          xp + xn = (1 - N / P) • xp + ∑ p ∈ Gp ×ˢ Gn, ((c p.1 * c p.2) / P) • w p := by
        rw [Finset.sum_product]
        have hinner : ∀ u ∈ Gp,
            (∑ v ∈ Gn, ((c u * c v) / P) • w (u, v)) =
              ((c u * φ u) / P) • xn + ((c u * N) / P) • u := by
          intro u _
          have hterm : ∀ v ∈ Gn,
              ((c u * c v) / P) • w (u, v) =
                ((c u * φ u) / P) • (c v • v) + (c u / P) • ((c v * (-φ v)) • u) := by
            intro v _
            dsimp only [w]
            rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
            congr 1 <;> congr 1 <;> ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
            ← Finset.smul_sum, ← Finset.sum_smul]
          congr 1
          dsimp only [N]
          rw [smul_smul]
          congr 1
          ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hsum1 : (∑ u ∈ Gp, (c u * φ u) / P) = 1 := by
          rw [← Finset.sum_div]
          exact div_self hP_pos.ne'
        have hsum2 : (∑ u ∈ Gp, ((c u * N) / P) • u) = (N / P) • xp := by
          dsimp only [xp]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_smul]
          congr 1
          ring
        rw [hsum1, one_smul, hsum2, sub_smul, one_smul]
        abel
      rw [show xp + xz + xn = (xp + xn) + xz by abel, hcross_eq]
      refine coneHull_add G' (coneHull_add G'
        (coneHull_smul G' (sub_nonneg.mpr ((div_le_one hP_pos).mpr hNP)) hxp_mem) ?_) hxz_mem
      exact sum_mem_coneHull_of_subset G' (Gp ×ˢ Gn) w
        (fun p hp ↦ mem_coneHull_self (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
        (fun p ↦ (c p.1 * c p.2) / P)
        (fun p hp ↦ div_nonneg (mul_nonneg
          (hc p.1 (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1)
          (hc p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1)) hP_pos.le)
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨?_, ?_⟩
    · refine sum_mem_coneHull_of_subset G G' (fun g ↦ g) (fun g hg ↦ ?_) c hc
      rcases Finset.mem_union.mp hg with h1 | hcross
      · rcases Finset.mem_union.mp h1 with hu | hz
        · exact mem_coneHull_self (Finset.mem_filter.mp hu).1
        · exact mem_coneHull_self (Finset.mem_filter.mp hz).1
      · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hcross
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        dsimp only [w]
        rw [sub_eq_add_neg, ← neg_smul]
        exact coneHull_add G
          (coneHull_smul G (Finset.mem_filter.mp hu).2.le
            (mem_coneHull_self (Finset.mem_filter.mp hv).1))
          (coneHull_smul G (by linarith [(Finset.mem_filter.mp hv).2])
            (mem_coneHull_self (Finset.mem_filter.mp hu).1))
    · rw [Set.mem_ofPred_eq, map_sum]
      refine Finset.sum_nonneg fun g hg ↦ ?_
      rw [map_smul, smul_eq_mul]
      refine mul_nonneg (hc g hg) ?_
      rcases Finset.mem_union.mp hg with h1 | hcross
      · rcases Finset.mem_union.mp h1 with hu | hz
        · exact (Finset.mem_filter.mp hu).2.le
        · exact (Finset.mem_filter.mp hz).2.ge
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hcross
        dsimp only [w]
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith

private lemma coneHull_inter_finset_halfspaces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Finset E) {ι : Type*} (s : Finset ι) (φ : ι → (E →ₗ[ℝ] ℝ)) :
    ∃ G' : Finset E, coneHull G ∩ {x | ∀ i ∈ s, 0 ≤ φ i x} = coneHull G' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G, by simp⟩
  | insert a s _ ih =>
    obtain ⟨G₁, hG₁⟩ := ih
    obtain ⟨G₂, hG₂⟩ := coneHull_inter_halfspace G₁ (φ a)
    refine ⟨G₂, ?_⟩
    have hset : coneHull G ∩ {x | ∀ i ∈ insert a s, 0 ≤ φ i x} =
        (coneHull G ∩ {x | ∀ i ∈ s, 0 ≤ φ i x}) ∩ {x | 0 ≤ φ a x} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hset, hG₁, hG₂]

private lemma exists_linearIndependent_subset_coneHull {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (m : ℕ) (S : Finset E), S.card ≤ m → ∀ {x : E}, x ∈ coneHull S →
      ∃ B ∈ S.powerset, LinearIndependent ℝ (fun g : B ↦ g.1) ∧ x ∈ coneHull B
  | 0, S, hcard, x, hx => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    exact ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl _), linearIndependent_empty_type, hx⟩
  | m + 1, S, hcard, x, hx => by
    classical
    obtain ⟨c, hc, rfl⟩ := hx
    by_cases hzero : ∃ g ∈ S, c g = 0
    · obtain ⟨g, hgS, hcg⟩ := hzero
      have hx' : (∑ y ∈ S, c y • y) ∈ coneHull (S.erase g) := by
        refine ⟨c, fun y hy ↦ hc y (Finset.erase_subset g S hy), ?_⟩
        rw [← Finset.add_sum_erase S (fun y ↦ c y • y) hgS, hcg, zero_smul, zero_add]
      obtain ⟨B, hB, hli, hxB⟩ := exists_linearIndependent_subset_coneHull m (S.erase g)
        (by have := Finset.card_erase_lt_of_mem hgS; omega) hx'
      exact ⟨B,
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans (Finset.erase_subset g S)),
        hli, hxB⟩
    · push Not at hzero
      have hc_pos : ∀ g ∈ S, 0 < c g := fun g hg ↦ lt_of_le_of_ne (hc g hg) (Ne.symm (hzero g hg))
      by_cases hli : LinearIndependent ℝ (fun g : S ↦ g.1)
      · exact ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _), hli, ⟨c, hc, rfl⟩⟩
      · obtain ⟨a, ha_sum, g₀, hg₀⟩ := Fintype.not_linearIndependent_iff.mp hli
        have hex_pos : ∃ b : S → ℝ,
            Fintype.linearCombination ℝ (fun g : S ↦ g.1) b = 0 ∧ ∃ g : S, 0 < b g := by
          rcases lt_or_gt_of_ne hg₀ with hlt | hgt
          · exact ⟨-a, by rw [map_neg, Fintype.linearCombination_apply, ha_sum, neg_zero],
              g₀, neg_pos.mpr hlt⟩
          · exact ⟨a, ha_sum, g₀, hgt⟩
        obtain ⟨b, hb_sum, gPos, hgPos⟩ := hex_pos
        let P : Finset S := Finset.univ.filter fun g ↦ 0 < b g
        obtain ⟨g₁, hg₁P, hg₁_min⟩ :=
          P.exists_min_image (fun g ↦ c g.1 / b g)
            ⟨gPos, Finset.mem_filter.mpr ⟨Finset.mem_univ gPos, hgPos⟩⟩
        have hb1_pos : 0 < b g₁ := (Finset.mem_filter.mp hg₁P).2
        let t : ℝ := c g₁.1 / b g₁
        have ht_pos : 0 < t := div_pos (hc_pos g₁.1 g₁.2) hb1_pos
        let c' : E → ℝ := fun y ↦ if hy : y ∈ S then c y - t * b ⟨y, hy⟩ else 0
        have hc'_nonneg : ∀ y ∈ S, 0 ≤ c' y := by
          intro y hy
          simp only [c', hy, ↓reduceDIte]
          by_cases hby : 0 < b ⟨y, hy⟩
          · have hmul : t * b ⟨y, hy⟩ ≤ c y := (le_div_iff₀ hby).mp
              (hg₁_min ⟨y, hy⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩))
            linarith
          · have hmul0 : t * b ⟨y, hy⟩ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hby)
            linarith [hc_pos y hy]
        have hc'1 : c' g₁.1 = 0 := by
          simp only [c', g₁.2, ↓reduceDIte, t]
          rw [div_mul_cancel₀ _ hb1_pos.ne', sub_self]
        have hsum_eq : (∑ y ∈ S, c y • y) = ∑ y ∈ S.erase g₁.1, c' y • y := by
          have hsub_sum : (∑ y ∈ S, c' y • y) = ∑ y ∈ S, c y • y := by
            have hcoe : (∑ y ∈ S, c' y • y) = ∑ g : S, (c g.1 - t * b g) • g.1 := by
              rw [← Finset.sum_coe_sort S]
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              simp only [c', g.2, ↓reduceDIte]
            rw [hcoe]
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            have hsmul : (∑ g : S, (t * b g) • g.1) = t • ∑ g : S, b g • g.1 := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun g _ ↦ (smul_smul t (b g) g.1).symm
            have hb0 : (∑ g : S, b g • g.1) = 0 :=
              (Fintype.linearCombination_apply ℝ (fun g : S ↦ g.1) b).symm.trans hb_sum
            rw [hsmul, hb0, smul_zero, sub_zero]
            exact Finset.sum_coe_sort S fun y ↦ c y • y
          rw [← hsub_sum, ← Finset.add_sum_erase S (fun y ↦ c' y • y) g₁.2, hc'1, zero_smul,
            zero_add]
        have hx' : (∑ y ∈ S, c y • y) ∈ coneHull (S.erase g₁.1) :=
          hsum_eq ▸ ⟨c', fun y hy ↦ hc'_nonneg y (Finset.erase_subset g₁.1 S hy), rfl⟩
        obtain ⟨B, hB, hliB, hxB⟩ := exists_linearIndependent_subset_coneHull m (S.erase g₁.1)
          (by have := Finset.card_erase_lt_of_mem g₁.2; omega) hx'
        exact ⟨B,
          Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans (Finset.erase_subset g₁.1 S)),
          hliB, hxB⟩

private lemma isClosed_coneHull_of_linearIndependent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Finset E) (hB : LinearIndependent ℝ (fun g : B ↦ g.1)) :
    IsClosed (coneHull B) := by
  classical
  let T : (B → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun g : B ↦ g.1)
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext g
    exact Fintype.linearIndependent_iff.mp hB c
      (by simpa [T, Fintype.linearCombination_apply] using hc) g
  let eC : (B → ℝ) ≃L[ℝ] LinearMap.range T :=
    (LinearEquiv.ofInjective T hT_inj).toContinuousLinearEquiv
  let orthant : Set (B → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ici 0
  have himage_closed_range : IsClosed (eC '' orthant) :=
    eC.toHomeomorph.isClosed_image.mpr (isClosed_set_pi fun _ _ ↦ isClosed_Ici)
  have hrange_closed : IsClosed (LinearMap.range T : Set E) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range T)
  have himage_closed : IsClosed (Subtype.val '' (eC '' orthant)) :=
    hrange_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp himage_closed_range
  have heq : coneHull B = Subtype.val '' (eC '' orthant) := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨T (fun g : B ↦ c g.1), ⟨_, rfl⟩⟩,
        ⟨fun g : B ↦ c g.1, fun g _ ↦ hc g.1 g.2, rfl⟩, ?_⟩
      change T (fun g : B ↦ c g.1) = ∑ g ∈ B, c g • g
      rw [Fintype.linearCombination_apply, Finset.sum_coe_sort B (fun g ↦ c g • g)]
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨fun y ↦ if hy : y ∈ B then c ⟨y, hy⟩ else 0, fun y hy ↦ ?_, ?_⟩
      · simpa [hy] using hc ⟨y, hy⟩ (Set.mem_univ _)
      · change T c = _
        rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort B]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [g.2]
  rwa [heq]

private lemma isClosed_coneHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Finset E) :
    IsClosed (coneHull G) := by
  classical
  have hunion : coneHull G =
      ⋃ B ∈ G.powerset, if LinearIndependent ℝ (fun g : B ↦ g.1) then coneHull B else ∅ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_powerset]
    constructor
    · intro hx
      obtain ⟨B, hB, hli, hxB⟩ :=
        exists_linearIndependent_subset_coneHull G.card G le_rfl hx
      exact ⟨B, Finset.mem_powerset.mp hB, by rwa [ite_eq_left_iff.mpr fun h ↦ absurd hli h]⟩
    · rintro ⟨B, hBG, hxB⟩
      split_ifs at hxB with hli
      · obtain ⟨c, hc, rfl⟩ := hxB
        exact sum_mem_coneHull_of_subset G B (fun g ↦ g)
          (fun g hg ↦ mem_coneHull_self (hBG hg)) c hc
      · exact absurd hxB (Set.notMem_empty x)
  rw [hunion]
  refine G.powerset.finite_toSet.isClosed_biUnion fun B _ ↦ ?_
  split_ifs with hli
  · exact isClosed_coneHull_of_linearIndependent B hli
  · exact isClosed_empty

private lemma exists_forall_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (f : Fin r → (V →ₗ[ℝ] ℝ)) (hf : ∀ a, f a ≠ 0) (J : Finset (Fin r)) :
    ∃ v : V, ∀ a ∈ J, f a v ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a J _ ih =>
    obtain ⟨v₀, hv₀⟩ := ih
    obtain ⟨w, hw⟩ : ∃ w : V, f a w ≠ 0 := by
      by_contra h
      push Not at h
      exact hf a (LinearMap.ext h)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a J).image fun b ↦ -(f b v₀) / (f b w))
    refine ⟨v₀ + t • w, fun b hb ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hbw : f b w = 0
    · have hba : b ≠ a := fun h ↦ hw (h ▸ hbw)
      rw [hbw, mul_zero, add_zero]
      exact hv₀ b ((Finset.mem_insert.mp hb).resolve_left hba)
    · intro hzero
      apply ht
      refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      field_simp [hbw]
      linarith

private lemma nonneg_of_frequently_pos {u v : ℝ} (hv : v ≠ 0)
    (hfreq : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < u + (1 / ((m : ℝ) + 1)) * v) :
    0 ≤ u := by
  by_contra hlt
  push Not at hlt
  have hneg_pos : 0 < -u := neg_pos.mpr hlt
  have hav_pos : 0 < |v| := abs_pos.mpr hv
  obtain ⟨M, hM⟩ := exists_nat_gt (|v| / (-u))
  obtain ⟨m, hmM, hm_pos⟩ := hfreq M
  have htm_pos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  have hbound1 : -u < |v| / ((m : ℝ) + 1) := by
    have hpos : (1 : ℝ) / ((m : ℝ) + 1) * v ≤ (1 : ℝ) / ((m : ℝ) + 1) * |v| :=
      mul_le_mul_of_nonneg_left (le_abs_self v) htm_pos.le
    simp_rw [one_div, inv_mul_eq_div] at hpos hm_pos
    linarith
  have hbound2 : |v| / ((m : ℝ) + 1) < -u := by
    have hm_gt : |v| / (-u) < (m : ℝ) + 1 :=
      lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ m + 1))
    exact (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ hneg_pos).mp hm_gt |>.trans_eq (mul_comm _ _))
  linarith

private lemma exists_mem_realizedSignPatterns_closedChamber {V : Type*}
    [AddCommGroup V] [Module ℝ V] {r : ℕ} (f : Fin r → (V →ₗ[ℝ] ℝ))
    (hf : ∀ a, f a ≠ 0) (x : V) :
    ∃ s ∈ realizedSignPatterns f, ∀ a : Fin r, if s a then 0 ≤ f a x else f a x ≤ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_forall_apply_ne_zero f hf Finset.univ
  let bad : Finset ℝ := Finset.univ.image fun a : Fin r ↦ -(f a x) / (f a v)
  let badPos : Finset ℝ := bad.filter fun t ↦ 0 < t
  let T : ℝ := if h : badPos.Nonempty then badPos.min' h else 1
  have hT_pos : 0 < T := by
    dsimp only [T]
    split_ifs with h
    · exact (Finset.mem_filter.mp (badPos.min'_mem h)).2
    · exact zero_lt_one
  have hgood : ∀ t : ℝ, 0 < t → t < T → ∀ a : Fin r, f a (x + t • v) ≠ 0 := by
    intro t ht_pos ht_lt a hzero
    have ht_pos_bad : t ∈ badPos := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨a, Finset.mem_univ a, by
        rw [map_add, map_smul, smul_eq_mul] at hzero
        field_simp [hv a (Finset.mem_univ a)]
        linarith⟩, ht_pos⟩
    have hle : T ≤ t := by
      dsimp only [T]
      split_ifs with h
      · exact badPos.min'_le t ht_pos_bad
      · exact absurd ⟨t, ht_pos_bad⟩ h
    linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hT_pos
  let seq : ℕ → (Fin r → Bool) := fun m a ↦ decide (0 < f a (x + (1 / ((m : ℝ) + 1)) • v))
  obtain ⟨s₀, hs₀_inf⟩ := Finite.exists_infinite_fiber seq
  have hex_ge : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ seq m = s₀ := fun M ↦ by
    have hinf : ({m : ℕ | seq m = s₀} \ {m : ℕ | m < M}).Infinite :=
      (Set.infinite_coe_iff.mp hs₀_inf).sdiff (Set.finite_lt_nat M)
    obtain ⟨m, hm1, hm2⟩ := hinf.nonempty
    exact ⟨m, not_lt.mp hm2, hm1⟩
  obtain ⟨m₀, hm₀N, hm₀_eq⟩ := hex_ge N
  have ht₀_lt : (1 : ℝ) / ((m₀ : ℝ) + 1) < T := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₀N 1)) hN
  refine ⟨s₀, (mem_realizedSignPatterns f s₀).mpr
    ⟨x + ((1 : ℝ) / ((m₀ : ℝ) + 1)) • v, hgood _ (by positivity) ht₀_lt, hm₀_eq⟩, fun a ↦ ?_⟩
  have hva : f a v ≠ 0 := hv a (Finset.mem_univ a)
  cases hs₀a : s₀ a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : 0 ≤ -f a x := nonneg_of_frequently_pos (neg_ne_zero.mpr hva) fun M ↦ by
      obtain ⟨m, hmM, hm_eq⟩ := hex_ge (max N M)
      have hmN : N ≤ m := le_trans (le_max_left N M) hmM
      have htm_lt : (1 : ℝ) / ((m : ℝ) + 1) < T := lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmN 1)) hN
      have hne0 := hgood _ (by positivity) htm_lt a
      have hdec : decide (0 < f a (x + ((1 : ℝ) / ((m : ℝ) + 1)) • v)) = false := by
        simpa [seq, hs₀a] using congrFun hm_eq a
      have hlt0 : f a (x + ((1 : ℝ) / ((m : ℝ) + 1)) • v) < 0 :=
        lt_of_le_of_ne (le_of_not_gt (decide_eq_false_iff_not.mp hdec)) hne0
      rw [map_add, map_smul, smul_eq_mul] at hlt0
      exact ⟨m, le_trans (le_max_right N M) hmM, by linarith⟩
    linarith
  · simp only [↓reduceIte]
    exact nonneg_of_frequently_pos hva fun M ↦ by
      obtain ⟨m, hmM, hm_eq⟩ := hex_ge M
      have hdec : decide (0 < f a (x + ((1 : ℝ) / ((m : ℝ) + 1)) • v)) = true := by
        simpa [seq, hs₀a] using congrFun hm_eq a
      have hgt0 := decide_eq_true_eq.mp hdec
      rw [map_add, map_smul, smul_eq_mul] at hgt0
      exact ⟨m, hmM, hgt0⟩

private lemma split_relu_cone {m₀ m₁ k : ℕ} (hk : 1 ≤ k) (_hm₁ : 1 ≤ m₁)
    (WL : Matrix (Fin m₁) (Fin m₀) ℝ) (C : Set (Fin m₀ → ℝ))
    (hC_ne : C.Nonempty) (hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hC_smul : ∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C)
    (hC_gen : ∃ G : Finset (Fin m₀ → ℝ), C = coneHull G)
    (hC_dim : Module.finrank ℝ (Submodule.span ℝ C) ≤ k) :
    ∃ pieces : Finset (Set (Fin m₁ → ℝ)),
      TauCeti.Probability.reluVec '' (WL.mulVec '' C) = ⋃ D ∈ pieces, D ∧
      (∀ D ∈ pieces, D.Nonempty ∧
        (∀ x ∈ D, ∀ y ∈ D, x + y ∈ D) ∧
        (∀ x ∈ D, ∀ c : ℝ, 0 ≤ c → c • x ∈ D) ∧
        (∃ G : Finset (Fin m₁ → ℝ), D = coneHull G) ∧
        Module.finrank ℝ (Submodule.span ℝ D) ≤ k) ∧
      pieces.card ≤ 2 * ∑ j ∈ Finset.range k, (m₁ - 1).choose j := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨G_C, hG_C⟩ := hC_gen
  let V : Submodule ℝ (Fin m₀ → ℝ) := Submodule.span ℝ C
  let f : Fin m₁ → (V →ₗ[ℝ] ℝ) := fun i ↦ (LinearMap.proj i).comp (WL.mulVecLin.comp V.subtype)
  let Inz : Finset (Fin m₁) := Finset.univ.filter fun i ↦ f i ≠ 0
  by_cases hInz : Inz = ∅
  · have hf0 : ∀ i : Fin m₁, f i = 0 := fun i ↦ by
      by_contra hne
      exact Finset.notMem_empty i (hInz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    refine ⟨{({0} : Set (Fin m₁ → ℝ))}, ?_, ?_, ?_⟩
    · ext y
      simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_singleton,
        exists_prop, exists_eq_left, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        ext i
        have hxi0 : WL.mulVec x i = 0 := by
          simpa [f] using LinearMap.congr_fun (hf0 i) ⟨x, Submodule.subset_span hx⟩
        rw [TauCeti.Probability.reluVec_apply, hxi0, TauCeti.Probability.relu_zero, Pi.zero_apply]
      · rintro rfl
        refine ⟨WL.mulVec x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
        ext i
        have hxi0 : WL.mulVec x₀ i = 0 := by
          simpa [f] using LinearMap.congr_fun (hf0 i) ⟨x₀, Submodule.subset_span hx₀⟩
        rw [TauCeti.Probability.reluVec_apply, hxi0, TauCeti.Probability.relu_zero, Pi.zero_apply]
    · intro D hD
      rw [Finset.mem_singleton.mp hD]
      refine ⟨⟨0, Set.mem_singleton 0⟩,
        fun x hx y hy ↦ by simp [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy],
        fun x hx c _ ↦ by simp [Set.mem_singleton_iff.mp hx],
        ⟨∅, ?_⟩, ?_⟩
      · ext x
        refine ⟨fun hx ↦ ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩,
          fun ⟨_, _, hx⟩ ↦ hx ▸ by simp⟩
        rw [Set.mem_singleton_iff.mp hx, Finset.sum_empty]
      · rw [Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le _
    · rw [Finset.card_singleton]
      have hsum1 : 1 ≤ ∑ j ∈ Finset.range k, (m₁ - 1).choose j := by
        simpa using Finset.single_le_sum (f := fun j ↦ (m₁ - 1).choose j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
      omega
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hInz
    let r : ℕ := Inz.card
    have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    have hr_le : r ≤ m₁ := by simpa [r] using Finset.card_le_univ Inz
    let e : Fin r ≃ Inz := Inz.equivFin.symm
    let fnz : Fin r → (V →ₗ[ℝ] ℝ) := fun a ↦ f (e a).1
    have hfnz : ∀ a, fnz a ≠ 0 := fun a ↦ (Finset.mem_filter.mp (e a).2).2
    let P : Finset (Fin r → Bool) := realizedSignPatterns fnz
    let φ : (Fin r → Bool) → Fin r → ((Fin m₀ → ℝ) →ₗ[ℝ] ℝ) := fun s a ↦
      if s a then (LinearMap.proj (e a).1).comp WL.mulVecLin
      else -((LinearMap.proj (e a).1).comp WL.mulVecLin)
    let Csub : (Fin r → Bool) → Set (Fin m₀ → ℝ) := fun s ↦
      C ∩ {x | ∀ a : Fin r, 0 ≤ φ s a x}
    let mask : (Fin r → Bool) → Fin m₁ → Bool := fun s i ↦
      if h : i ∈ Inz then s (e.symm ⟨i, h⟩) else false
    let T : (Fin r → Bool) → (Fin m₀ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ) := fun s ↦
      (TauCeti.Probability.reluMask (mask s) * WL).mulVecLin
    let piece : (Fin r → Bool) → Set (Fin m₁ → ℝ) := fun s ↦ T s '' Csub s
    refine ⟨P.image piece, ?_, ?_, ?_⟩
    · have hrelu_eq : ∀ s (x : Fin m₀ → ℝ), x ∈ Csub s →
          TauCeti.Probability.reluVec (WL.mulVec x) = T s x := by
        intro s x ⟨hxC, hxφ⟩
        ext i
        rw [TauCeti.Probability.reluVec_apply]
        change _ = ((TauCeti.Probability.reluMask (mask s) * WL).mulVec x) i
        rw [← Matrix.mulVec_mulVec, TauCeti.Probability.reluMask_mulVec]
        dsimp only [mask]
        by_cases hi : i ∈ Inz
        · simp only [hi, ↓reduceDIte]
          set a : Fin r := e.symm ⟨i, hi⟩
          have hea : (e a).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          have haφ := hxφ a
          dsimp only [φ] at haφ
          rw [hea] at haφ
          cases hsa : s a
          · simp only [hsa, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply,
              LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply, neg_nonneg]
              at haφ
            rw [TauCeti.Probability.relu_of_nonpos haφ]
            simp
          · simp only [hsa, ↓reduceIte, LinearMap.comp_apply, Matrix.mulVecLin_apply,
              LinearMap.proj_apply] at haφ
            rw [TauCeti.Probability.relu_of_nonneg haφ]
            simp
        · simp only [hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, zero_mul]
          have hfi0 : f i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have hxi0 : WL.mulVec x i = 0 := by
            simpa [f] using LinearMap.congr_fun hfi0 ⟨x, Submodule.subset_span hxC⟩
          rw [hxi0, TauCeti.Probability.relu_zero]
      have hC_cov : C = ⋃ s ∈ P, Csub s := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · intro hxC
          obtain ⟨s, hsP, hsx⟩ :=
            exists_mem_realizedSignPatterns_closedChamber fnz hfnz ⟨x, Submodule.subset_span hxC⟩
          refine ⟨s, hsP, hxC, fun a ↦ ?_⟩
          have ha := hsx a
          dsimp only [φ]
          split_ifs with hsa
          · simp only [hsa] at ha
            simpa [fnz, f] using ha
          · simp only [hsa] at ha
            simpa [fnz, f] using neg_nonneg.mpr ha
        · rintro ⟨s, _, hxC, _⟩
          exact hxC
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
        have hxC' : x ∈ ⋃ s ∈ P, Csub s := hC_cov ▸ hxC
        simp only [Set.mem_iUnion, exists_prop] at hxC'
        obtain ⟨s, hsP, hxCs⟩ := hxC'
        exact ⟨piece s, ⟨s, hsP, rfl⟩, x, hxCs, (hrelu_eq s x hxCs).symm⟩
      · rintro ⟨_, ⟨s, _, rfl⟩, x, hxCs, rfl⟩
        exact ⟨WL.mulVec x, ⟨x, hxCs.1, rfl⟩, hrelu_eq s x hxCs⟩
    · intro D hD
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hD
      have h0Cs : (0 : Fin m₀ → ℝ) ∈ Csub s :=
        ⟨by simpa using hC_smul x₀ hx₀ 0 le_rfl, fun a ↦ by simp⟩
      refine ⟨⟨0, ⟨0, h0Cs, map_zero (T s)⟩⟩, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        refine ⟨x + y, ⟨hC_add x hx.1 y hy.1, fun a ↦ ?_⟩, map_add (T s) x y⟩
        rw [map_add]
        exact add_nonneg (hx.2 a) (hy.2 a)
      · rintro _ ⟨x, hx, rfl⟩ c hc
        refine ⟨c • x, ⟨hC_smul x hx.1 c hc, fun a ↦ ?_⟩, map_smul (T s) c x⟩
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg hc (hx.2 a)
      · obtain ⟨G₁, hG₁⟩ := coneHull_inter_finset_halfspaces G_C Finset.univ (φ s)
        refine ⟨G₁.image (T s), ?_⟩
        have hCsub_eq : Csub s = coneHull G₁ := by
          dsimp only [Csub]
          rw [hG_C, ← hG₁]
          ext x
          simp
        dsimp only [piece]
        rw [hCsub_eq, map_coneHull]
      · have hsub_span : Submodule.span ℝ (piece s) ≤ (Submodule.span ℝ C).map (T s) := by
          rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          exact Submodule.mem_map_of_mem (Submodule.subset_span hx.1)
        exact (Submodule.finrank_mono hsub_span).trans ((Submodule.finrank_map_le _ _).trans hC_dim)
    · refine Finset.card_image_le.trans ?_
      exact (card_realizedSignPatterns_le hk hr_pos hC_dim fnz).trans
        (Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ ↦
          Nat.choose_le_choose j (Nat.sub_le_sub_right hr_le 1)))

private lemma exists_cone_cover_reluNet {L : ℕ} :
    ∀ (dims : Fin (L + 1) → ℕ)
      (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
      {r : ℕ}, 1 ≤ r → dims 0 ≤ r → (∀ l : Fin L, 1 ≤ dims l.succ) →
      ∃ cones : Finset (Set (Fin (dims (Fin.last L)) → ℝ)),
        Set.range (TauCeti.Probability.reluNet dims W) = ⋃ C ∈ cones, C ∧
        (∀ C ∈ cones, C.Nonempty ∧
          (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
          (∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C) ∧
          (∃ G : Finset (Fin (dims (Fin.last L)) → ℝ), C = coneHull G) ∧
          Module.finrank ℝ (Submodule.span ℝ C) ≤ r) ∧
        cones.card ≤
          ∏ l : Fin L, 2 * ∑ j ∈ Finset.range r, (dims l.succ - 1).choose j := by
  induction L with
  | zero =>
    intro dims _ r hr h0 _
    classical
    obtain ⟨G, hG⟩ := coneHull_univ_fin (dims 0)
    refine ⟨{Set.univ}, ?_, ?_, ?_⟩
    · ext x
      simp [TauCeti.Probability.reluNet_zero]
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      refine ⟨⟨0, Set.mem_univ 0⟩, fun _ _ _ _ ↦ Set.mem_univ _,
        fun _ _ _ _ ↦ Set.mem_univ _, ⟨G, hG⟩, ?_⟩
      have hspan : Submodule.span ℝ (Set.univ : Set (Fin (dims 0) → ℝ)) = ⊤ :=
        Submodule.span_univ
      rw [hspan, finrank_top, Module.finrank_fin_fun]
      exact h0
    · simp
  | succ L ih =>
    intro dims W r hr h0 hdims_pos
    classical
    let dims' : Fin (L + 1) → ℕ := fun j ↦ dims j.castSucc
    let W' : (l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ :=
      fun l ↦ W l.castSucc
    obtain ⟨cones', hcov', hprop', hcard'⟩ :=
      ih dims' W' hr h0 (fun l ↦ hdims_pos l.castSucc)
    let WL : Matrix (Fin (dims (Fin.last L).succ)) (Fin (dims (Fin.last L).castSucc)) ℝ :=
      W (Fin.last L)
    choose split hsplit_cov hsplit_prop hsplit_card using fun C (hC : C ∈ cones') ↦
      split_relu_cone hr (hdims_pos (Fin.last L)) WL C
        (hprop' C hC).1 (hprop' C hC).2.1 (hprop' C hC).2.2.1
        (hprop' C hC).2.2.2.1 (hprop' C hC).2.2.2.2
    refine ⟨cones'.attach.biUnion fun C ↦ split C.1 C.2, ?_, ?_, ?_⟩
    · have hcov_attach : Set.range (TauCeti.Probability.reluNet dims' W') =
          ⋃ C ∈ cones'.attach, C.1 := by
        rw [hcov']
        ext x
        simp
      rw [show TauCeti.Probability.reluNet dims W =
          fun z ↦ TauCeti.Probability.reluVec (WL.mulVec (TauCeti.Probability.reluNet dims' W' z))
          from funext (TauCeti.Probability.reluNet_succ dims W)]
      ext y
      simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, exists_prop]
      constructor
      · rintro ⟨z, rfl⟩
        have hz : TauCeti.Probability.reluNet dims' W' z ∈ ⋃ C ∈ cones'.attach, C.1 :=
          hcov_attach ▸ ⟨z, rfl⟩
        simp only [Set.mem_iUnion, Finset.mem_attach, true_and, exists_prop] at hz
        obtain ⟨C, hCu⟩ := hz
        have hy : TauCeti.Probability.reluVec (WL.mulVec (TauCeti.Probability.reluNet dims' W' z)) ∈
            ⋃ D ∈ split C.1 C.2, D :=
          (hsplit_cov C.1 C.2) ▸ ⟨_, ⟨_, hCu, rfl⟩, rfl⟩
        simp only [Set.mem_iUnion, exists_prop] at hy
        obtain ⟨D, hDs, hyD⟩ := hy
        exact ⟨D, ⟨C, hDs⟩, hyD⟩
      · rintro ⟨D, ⟨C, hDs⟩, hyD⟩
        have hy : y ∈ TauCeti.Probability.reluVec '' (WL.mulVec '' C.1) :=
          (hsplit_cov C.1 C.2) ▸ Set.mem_iUnion₂.mpr ⟨D, hDs, hyD⟩
        obtain ⟨_, ⟨u, huC, rfl⟩, rfl⟩ := hy
        have hu : u ∈ Set.range (TauCeti.Probability.reluNet dims' W') :=
          hcov' ▸ Set.mem_iUnion₂.mpr ⟨C.1, C.2, huC⟩
        obtain ⟨z, rfl⟩ := hu
        exact ⟨z, rfl⟩
    · intro D hD
      obtain ⟨C, _, hDs⟩ := Finset.mem_biUnion.mp hD
      exact hsplit_prop C.1 C.2 D hDs
    · calc (cones'.attach.biUnion fun C ↦ split C.1 C.2).card
        _ ≤ ∑ C ∈ cones'.attach, (split C.1 C.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ cones'.attach,
              (2 * ∑ j ∈ Finset.range r, (dims (Fin.last L).succ - 1).choose j) :=
            Finset.sum_le_sum fun C _ ↦ hsplit_card C.1 C.2
        _ = cones'.card *
              (2 * ∑ j ∈ Finset.range r, (dims (Fin.last L).succ - 1).choose j) := by
            simp
        _ ≤ (∏ l : Fin L, 2 * ∑ j ∈ Finset.range r, (dims' l.succ - 1).choose j) *
              (2 * ∑ j ∈ Finset.range r, (dims (Fin.last L).succ - 1).choose j) :=
            Nat.mul_le_mul_right _ hcard'
        _ = ∏ l : Fin (L + 1), 2 * ∑ j ∈ Finset.range r, (dims l.succ - 1).choose j := by
            rw [Fin.prod_univ_castSucc]
            rfl

private lemma image_cone_cover_euclidean {m r n : ℕ}
    (Φ : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {S : Set (Fin m → ℝ)} (conesH : Finset (Set (Fin m → ℝ)))
    (hcovH : S = ⋃ C ∈ conesH, C)
    (hpropH : ∀ C ∈ conesH, C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
      (∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C) ∧
      (∃ G : Finset (Fin m → ℝ), C = coneHull G) ∧
      Module.finrank ℝ (Submodule.span ℝ C) ≤ r)
    (h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ '' S) :
    let cones : Finset (Set (EuclideanSpace ℝ (Fin n))) := conesH.image fun C ↦ Φ '' C
    1 ≤ cones.card ∧
    Φ '' S = ⋃ D ∈ cones, D ∧
    (∀ D ∈ cones, IsConvexCone D ∧ D.Nonempty ∧ IsClosed D ∧
      Module.finrank ℝ (Submodule.span ℝ D) ≤ r) ∧
    cones.card ≤ conesH.card := by
  classical
  intro cones
  have hcov : Φ '' S = ⋃ D ∈ cones, D := by
    rw [hcovH]
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop, cones]
    constructor
    · rintro ⟨x, ⟨C, hC, hx⟩, rfl⟩
      exact ⟨Φ '' C, ⟨C, hC, rfl⟩, x, hx, rfl⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, x, hx, rfl⟩
      exact ⟨x, ⟨C, hC, hx⟩, rfl⟩
  have hpos : 1 ≤ cones.card := by
    obtain ⟨D, hD, _⟩ := Set.mem_iUnion₂.mp (hcov ▸ h0mem)
    exact Finset.card_pos.mpr ⟨D, hD⟩
  refine ⟨hpos, hcov, fun D hD ↦ ?_, Finset.card_image_le⟩
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨⟨x₀, hx₀⟩, hC_add, hC_smul, ⟨G_C, hG_C⟩, hC_dim⟩ := hpropH C hC
  have hcone : IsConvexCone (Φ '' C) := by
    rw [isConvexCone_def]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb _
      rw [← map_smul, ← map_smul, ← map_add]
      exact ⟨a • x + b • y, hC_add _ (hC_smul x hx a ha) _ (hC_smul y hy b hb), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ c hc
      rw [← map_smul]
      exact ⟨c • x, hC_smul x hx c hc, rfl⟩
  refine ⟨hcone, ⟨Φ x₀, x₀, hx₀, rfl⟩, ?_, ?_⟩
  · rw [hG_C, map_coneHull]
    exact isClosed_coneHull _
  · have hsub : Submodule.span ℝ (Φ '' C) ≤ (Submodule.span ℝ C).map Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.mem_map_of_mem (Submodule.subset_span hx)
    exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le _ _).trans hC_dim)

/-- **Affine-piece cone decomposition of a generative network**: `G.rangeCone` is a union of a
finite collection `cones` of nonempty closed convex cones, each of linear span dimension at most
`k`, with `cones.card = 1` when `d = 1` and
`(cones.card : ℝ) ≤ (2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (k * (d - 1))` when `2 ≤ d`. -/
theorem GenerativeNetwork.exists_cone_cover (G : GenerativeNetwork k d n) :
    ∃ cones : Finset (Set (EuclideanSpace ℝ (Fin n))),
      1 ≤ cones.card ∧
      G.rangeCone = ⋃ C ∈ cones, C ∧
      (∀ C ∈ cones, IsConvexCone C ∧ C.Nonempty ∧ IsClosed C ∧
        Module.finrank ℝ (Submodule.span ℝ C) ≤ k) ∧
      (d = 1 → cones.card = 1) ∧
      (2 ≤ d → (cones.card : ℝ) ≤ (2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (k * (d - 1))) := by
  classical
  cases d with
  | zero =>
    let castLin : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun z i ↦ z (Fin.cast (G.dims_last.symm.trans G.dims_zero) i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let Φ : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp castLin
    have hrange : G.rangeCone = Φ '' Set.univ := by
      ext x
      simp only [GenerativeNetwork.mem_rangeCone_iff, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.ofLp, WithLp.ofLp_injective 2 ((G.ofLp_eval z).trans (G.evalVec_zero z.ofLp)).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨WithLp.toLp 2 z,
          WithLp.ofLp_injective 2 ((G.ofLp_eval (WithLp.toLp 2 z)).trans (G.evalVec_zero z))⟩
    obtain ⟨G_u, hG_u⟩ := coneHull_univ_fin k
    have hpropU : ∀ C ∈ ({(Set.univ : Set (Fin k → ℝ))} : Finset (Set (Fin k → ℝ))),
        C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
        (∀ x ∈ C, ∀ c : ℝ, 0 ≤ c → c • x ∈ C) ∧
        (∃ G : Finset (Fin k → ℝ), C = coneHull G) ∧
        Module.finrank ℝ (Submodule.span ℝ C) ≤ k := fun C hC ↦ by
      rw [Finset.mem_singleton.mp hC]
      refine ⟨⟨0, Set.mem_univ 0⟩, fun _ _ _ _ ↦ Set.mem_univ _,
        fun _ _ _ _ ↦ Set.mem_univ _, ⟨G_u, hG_u⟩, ?_⟩
      have hspan : Submodule.span ℝ (Set.univ : Set (Fin k → ℝ)) = ⊤ := Submodule.span_univ
      rw [hspan, finrank_top, Module.finrank_fin_fun]
    obtain ⟨hpos, hcov, hprop, _⟩ := image_cone_cover_euclidean Φ
      {(Set.univ : Set (Fin k → ℝ))} (by simp) hpropU (hrange ▸ G.zero_mem_rangeCone)
    exact ⟨_, hpos, hrange.trans hcov, hprop, fun h ↦ by omega, fun h ↦ by omega⟩
  | succ L =>
    let dimsH : Fin (L + 1) → ℕ := fun j ↦ G.dims j.castSucc
    let weightsH : (l : Fin L) →
        Matrix (Fin (dimsH l.succ)) (Fin (dimsH l.castSucc)) ℝ :=
      fun l ↦ G.weights l.castSucc
    obtain ⟨conesH, hcovH, hpropH, hcardH⟩ := exists_cone_cover_reluNet dimsH weightsH
      G.one_le_k (le_of_eq G.dims_zero) (fun l ↦ G.one_le_dims l.succ.castSucc)
    let mL : ℕ := dimsH (Fin.last L)
    let outLin : (Fin mL → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun h i ↦ (G.weights (Fin.last L)).mulVec h (Fin.cast G.dims_last.symm i)
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
    let Φ : (Fin mL → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp outLin
    have hrange_eq : G.rangeCone = Φ '' Set.range (TauCeti.Probability.reluNet dimsH weightsH) := by
      ext y
      simp only [GenerativeNetwork.mem_rangeCone_iff, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨TauCeti.Probability.reluNet dimsH weightsH (fun j ↦ z.ofLp (Fin.cast G.dims_zero j)),
          ⟨_, rfl⟩,
          WithLp.ofLp_injective 2 ((G.ofLp_eval z).trans (G.evalVec_succ z.ofLp)).symm⟩
      · rintro ⟨_, ⟨z₀, rfl⟩, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i ↦ z₀ (Fin.cast G.dims_zero.symm i)), ?_⟩
        apply WithLp.ofLp_injective 2
        have hz₀ : (fun j : Fin (dimsH 0) ↦
            (WithLp.toLp 2 (fun i ↦ z₀ (Fin.cast G.dims_zero.symm i))).ofLp
              (Fin.cast G.dims_zero j)) = z₀ := by
          ext j
          rfl
        rw [G.ofLp_eval, G.evalVec_succ, hz₀]
        rfl
    obtain ⟨hpos, hcov, hprop, hcard_img⟩ := image_cone_cover_euclidean Φ
      conesH hcovH hpropH (hrange_eq ▸ G.zero_mem_rangeCone)
    refine ⟨_, hpos, hrange_eq.trans hcov, hprop, ?_, ?_⟩
    · intro hd1
      have hL0 : L = 0 := by omega
      subst hL0
      have hcardH1 : conesH.card ≤ 1 := by simpa using hcardH
      have hcard_le : (conesH.image fun C ↦ Φ '' C).card ≤ 1 := hcard_img.trans hcardH1
      omega
    · intro hd2
      have hcard_nat : (conesH.image fun C ↦ Φ '' C).card ≤
          ∏ l : Fin L, 2 * ∑ j ∈ Finset.range k, (dimsH l.succ - 1).choose j :=
        hcard_img.trans hcardH
      have hcard_real : ((conesH.image fun C ↦ Φ '' C).card : ℝ) ≤
          ∏ l : Fin L, (2 : ℝ) * ∑ j ∈ Finset.range k, ((dimsH l.succ - 1).choose j : ℝ) := by
        exact_mod_cast hcard_nat
      have hprod_bound :
          (∏ l : Fin L, (2 : ℝ) * ∑ j ∈ Finset.range k, ((dimsH l.succ - 1).choose j : ℝ)) ≤
            ∏ l : Fin L, (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k) ^ k :=
        real_finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ by positivity)
          fun l _ ↦ two_mul_sum_choose_le G.one_le_k (G.k_le_dims l.succ.castSucc)
      have hprod_eq :
          (∏ l : Fin L, (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k) ^ k) =
            (2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (k * (L + 1 - 1)) := by
        rw [Nat.add_sub_cancel]
        have hpow : (∏ l : Fin L, (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k) ^ k) =
            (∏ l : Fin L, (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k)) ^ k :=
          Finset.prod_pow _ _ _
        have hbase : (∏ l : Fin L, (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k)) =
            (2 * Real.exp 1 / k) ^ L * ∏ l : Fin L, (dimsH l.succ : ℝ) := by
          have hterm : ∀ l : Fin L,
              (2 * Real.exp 1 * (dimsH l.succ : ℝ) / k) =
                (2 * Real.exp 1 / k) * (dimsH l.succ : ℝ) := fun l ↦ by ring
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hpow, hbase, mul_pow, ← pow_mul, mul_comm L k]
        have havg : (∏ l : Fin L, (dimsH l.succ : ℝ)) = G.avgHiddenWidth ^ L := by
          have hrpow := G.avgHiddenWidth_rpow_sub_one hd2
          exact hrpow.symm
        rw [havg, ← pow_mul, mul_comm L k, ← mul_pow]
        congr 1
        ring
      exact hcard_real.trans (hprod_bound.trans_eq hprod_eq)

/-- **Logarithmic cone-count bound**: for `2 ≤ d`, `G.rangeCone` is covered by `cones` nonempty
closed convex cones of dimension at most `k` with
`Real.log cones.card ≤ k * (d - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k)`. -/
theorem GenerativeNetwork.log_cone_count_le (G : GenerativeNetwork k d n) (hd : 2 ≤ d) :
    ∃ cones : Finset (Set (EuclideanSpace ℝ (Fin n))),
      1 ≤ cones.card ∧
      G.rangeCone = ⋃ C ∈ cones, C ∧
      (∀ C ∈ cones, IsConvexCone C ∧ C.Nonempty ∧ IsClosed C ∧
        Module.finrank ℝ (Submodule.span ℝ C) ≤ k) ∧
      Real.log cones.card ≤
        k * (d - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) := by
  obtain ⟨cones, hpos, hcov, hprop, _, hbound⟩ := G.exists_cone_cover
  refine ⟨cones, hpos, hcov, hprop, ?_⟩
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (hbound hd)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hlog
  exact hlog

end ConeDecomposition

/-! ### 4. Subspace covering of `Δ(range(G) - range(G))`, closedness, projection, and witnesses -/

section ExpansionAndWitnesses

/-- **Subspace covering of the piecewise linear expansion**: for `1 ≤ d`,
`piecewiseLinearExpansion G.diffCone` is covered by a nonempty finite collection `S` of linear
subspaces of dimension at most `2 * k` with
`Real.log S.card ≤ 2 * k * (d - 1) * Real.log (2 * Real.exp 1 * n / k)`. -/
theorem GenerativeNetwork.exists_subspace_cover_expansion (G : GenerativeNetwork k d n)
    (hd : 1 ≤ d) :
    ∃ S : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      1 ≤ S.card ∧
      piecewiseLinearExpansion G.diffCone =
        ⋃ V ∈ S, (V : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ V ∈ S, Module.finrank ℝ V ≤ 2 * k) ∧
      Real.log S.card ≤ 2 * k * (d - 1) * Real.log (2 * Real.exp 1 * n / k) := by
  classical
  obtain ⟨cones, _, hcov, hprop, hcard1, hcard2⟩ := G.exists_cone_cover
  have hdiff_eq : G.diffCone = ⋃ p ∈ cones ×ˢ cones, (p.1 - p.2) := by
    rw [GenerativeNetwork.diffCone_def, hcov]
    ext x
    simp only [Set.mem_sub, Set.mem_iUnion, Finset.mem_product, exists_prop]
    constructor
    · rintro ⟨u, ⟨C₁, hC₁, hu⟩, v, ⟨C₂, hC₂, hv⟩, rfl⟩
      exact ⟨(C₁, C₂), ⟨hC₁, hC₂⟩, u, hu, v, hv, rfl⟩
    · rintro ⟨⟨C₁, C₂⟩, ⟨hC₁, hC₂⟩, u, hu, v, hv, rfl⟩
      exact ⟨u, ⟨C₁, hC₁, hu⟩, v, ⟨C₂, hC₂, hv⟩, rfl⟩
  have hK_conv : ∀ p ∈ cones ×ˢ cones, IsConvexCone (p.1 - p.2) := fun p hp ↦ by
    rw [Finset.mem_product] at hp
    exact (hprop p.1 hp.1).1.sub (hprop p.2 hp.2).1
  have hK_ne : ∀ p ∈ cones ×ˢ cones, (p.1 - p.2).Nonempty := fun p hp ↦ by
    rw [Finset.mem_product] at hp
    obtain ⟨u, hu⟩ := (hprop p.1 hp.1).2.1
    obtain ⟨v, hv⟩ := (hprop p.2 hp.2).2.1
    exact ⟨u - v, u, hu, v, hv, rfl⟩
  have hK_dim : ∀ p ∈ cones ×ˢ cones,
      Module.finrank ℝ (Submodule.span ℝ (p.1 - p.2)) ≤ 2 * k := fun p hp ↦ by
    rw [Finset.mem_product] at hp
    have hsub : p.1 - p.2 ⊆
        (Submodule.span ℝ p.1 ⊔ Submodule.span ℝ p.2 :
          Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span hu))
        (Submodule.mem_sup_right (Submodule.subset_span hv))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ p.1) (Submodule.span ℝ p.2)
    have hmono := Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    have h1 := (hprop p.1 hp.1).2.2.2
    have h2 := (hprop p.2 hp.2).2.2.2
    omega
  obtain ⟨S, hScard_le, hScov, hSdim⟩ :=
    exists_finset_subspaces_piecewiseLinearExpansion (cones ×ˢ cones) (fun p ↦ p.1 - p.2)
      hK_conv hK_ne hdiff_eq hK_dim
  have hSpos : 1 ≤ S.card := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ⋃ V ∈ S, (V : Set (EuclideanSpace ℝ (Fin n))) :=
      hScov ▸ subset_piecewiseLinearExpansion (fun _ hx _ hc ↦ G.diffCone_smul hx hc)
        G.zero_mem_diffCone
    obtain ⟨V, hV, _⟩ := Set.mem_iUnion₂.mp h0
    exact Finset.card_pos.mpr ⟨V, hV⟩
  refine ⟨S, hSpos, hScov, hSdim, ?_⟩
  have hcones_bound : (cones.card : ℝ) ≤
      (2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (k * (d - 1)) := by
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · have hcard_eq : cones.card = 1 := hcard1 hd1.symm
      have hd_sub : d - 1 = 0 := by omega
      rw [hcard_eq, hd_sub, mul_zero, pow_zero, Nat.cast_one]
    · exact hcard2 hd2
  have hS_pow : (S.card : ℝ) ≤
      (2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (2 * k * (d - 1)) := by
    have h1 : (S.card : ℝ) ≤ (cones.card : ℝ) ^ 2 := by
      have hnat : S.card ≤ cones.card * cones.card := by
        simpa [Finset.card_product] using hScard_le
      exact_mod_cast hnat.trans_eq (sq cones.card).symm
    have h2 : (cones.card : ℝ) ^ 2 ≤
        ((2 * Real.exp 1 * G.avgHiddenWidth / k) ^ (k * (d - 1))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg cones.card) hcones_bound 2
    rw [← pow_mul, show k * (d - 1) * 2 = 2 * k * (d - 1) by ring] at h2
    exact h1.trans h2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr G.k_pos
  have havg_pos : 0 < 2 * Real.exp 1 * G.avgHiddenWidth / k := by
    have := G.avgHiddenWidth_pos
    positivity
  have hlog1 : Real.log (S.card : ℝ) ≤
      ((2 * k * (d - 1) : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hSpos) hS_pow
    rwa [Real.log_pow] at h
  have hlog2 : Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) ≤
      Real.log (2 * Real.exp 1 * n / k) :=
    Real.log_le_log havg_pos (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left G.avgHiddenWidth_le_n (by positivity)) hk_pos.le)
  have hcast_eq : ((2 * k * (d - 1) : ℕ) : ℝ) = (2 : ℝ) * (k : ℝ) * ((d : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    norm_num
  calc Real.log (S.card : ℝ)
    _ ≤ ((2 * k * (d - 1) : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) := hlog1
    _ ≤ ((2 * k * (d - 1) : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * n / k) :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = 2 * k * (d - 1) * Real.log (2 * Real.exp 1 * n / k) := by rw [hcast_eq]

/-- **Undersampled subspace covering bound**: whenever `2 * k ≤ n`,
`piecewiseLinearExpansion G.diffCone` is covered by a nonempty finite collection `S` of subspaces of
dimension at most `2 * k` with `Real.log S.card ≤ 12 * k * d * Real.log (n / k)`. -/
theorem GenerativeNetwork.exists_subspace_cover_expansion_undersampled
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n) :
    ∃ S : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      1 ≤ S.card ∧
      piecewiseLinearExpansion G.diffCone =
        ⋃ V ∈ S, (V : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ V ∈ S, Module.finrank ℝ V ≤ 2 * k) ∧
      Real.log S.card ≤ 12 * k * d * Real.log ((n : ℝ) / k) := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero
    have hkn_eq : k = n := G.dims_zero.symm.trans G.dims_last
    have hk2 := G.two_le_k
    omega
  obtain ⟨S, hSpos, hScov, hSdim, hSlog⟩ := G.exists_subspace_cover_expansion hd
  refine ⟨S, hSpos, hScov, hSdim, ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr G.k_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr G.n_pos
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hratio_ge : (2 : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast (by omega : 2 * k ≤ n)
  have h2e_le : 2 * Real.exp 1 ≤ ((n : ℝ) / k) ^ 5 := by
    have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2e32 : 2 * Real.exp 1 ≤ (2 : ℝ) ^ 5 := by linarith
    exact h2e32.trans (pow_le_pow_left₀ (by norm_num) hratio_ge 5)
  have harg_le : 2 * Real.exp 1 * n / k ≤ ((n : ℝ) / k) ^ 6 := by
    have hmul : 2 * Real.exp 1 * ((n : ℝ) / k) ≤ ((n : ℝ) / k) ^ 5 * ((n : ℝ) / k) :=
      mul_le_mul_of_nonneg_right h2e_le (by positivity)
    calc 2 * Real.exp 1 * n / k
      _ = 2 * Real.exp 1 * ((n : ℝ) / k) := by ring
      _ ≤ ((n : ℝ) / k) ^ 5 * ((n : ℝ) / k) := hmul
      _ = ((n : ℝ) / k) ^ 6 := by ring
  have hlog_step : Real.log (2 * Real.exp 1 * n / k) ≤ 6 * Real.log ((n : ℝ) / k) := by
    have h := Real.log_le_log (by positivity : 0 < 2 * Real.exp 1 * n / k) harg_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_nk_nonneg : 0 ≤ Real.log ((n : ℝ) / k) := Real.log_nonneg (by linarith)
  have hd1_le : ((d : ℝ) - 1) ≤ (d : ℝ) := by linarith
  calc Real.log (S.card : ℝ)
    _ ≤ 2 * k * ((d : ℝ) - 1) * Real.log (2 * Real.exp 1 * n / k) := hSlog
    _ ≤ 2 * k * ((d : ℝ) - 1) * (6 * Real.log ((n : ℝ) / k)) := by
        refine mul_le_mul_of_nonneg_left hlog_step ?_
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
    _ = 12 * k * ((d : ℝ) - 1) * Real.log ((n : ℝ) / k) := by ring
    _ ≤ 12 * k * d * Real.log ((n : ℝ) / k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1_le (by positivity)) hlog_nk_nonneg

/-- `G.rangeCone` is a closed subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem GenerativeNetwork.isClosed_rangeCone (G : GenerativeNetwork k d n) :
    IsClosed G.rangeCone := by
  obtain ⟨cones, _, hcov, hprop, _, _⟩ := G.exists_cone_cover
  rw [hcov]
  exact cones.finite_toSet.isClosed_biUnion fun C hC ↦ (hprop C hC).2.2.1

/-- **Existence of metric projections onto `range(G)`**: for every `x₀ ∈ ℝ^n`, there exists
`v₀ ∈ G.rangeCone` minimizing `‖x₀ - v‖` over `v ∈ G.rangeCone`. -/
theorem GenerativeNetwork.exists_metricProj_rangeCone (G : GenerativeNetwork k d n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ v₀ ∈ G.rangeCone, ∀ v ∈ G.rangeCone, ‖x₀ - v₀‖ ≤ ‖x₀ - v‖ := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := G.rangeCone ∩ Metric.closedBall x₀ ‖x₀‖
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x₀ ‖x₀‖).of_isClosed_subset
      (G.isClosed_rangeCone.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
    ⟨G.zero_mem_rangeCone, by simp [Metric.mem_closedBall, dist_zero_left]⟩
  obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_const.sub continuous_id).norm.continuousOn
  refine ⟨v₀, hv₀K.1, fun v hv ↦ ?_⟩
  by_cases hv_ball : v ∈ Metric.closedBall x₀ ‖x₀‖
  · exact hv₀_min ⟨hv, hv_ball⟩
  · rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hv_ball
    have h0_le : ‖x₀ - v₀‖ ≤ ‖x₀ - 0‖ := hv₀_min h0K
    rw [sub_zero] at h0_le
    exact le_trans h0_le hv_ball.le

/-- Concrete non-degenerate `(2, 2, 4)`-generative ReLU network witness with hidden width `3`. -/
def exampleGenerativeNetwork : GenerativeNetwork 2 2 4 where
  dims := ![2, 3, 4]
  weights := fun i ↦ match i with
    | 0 => !![1, 0; 0, 1; 1, 1]
    | 1 => !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, -1, 1]
  two_le_k := le_rfl
  dims_zero := rfl
  dims_last := rfl
  k_le_dims := fun i ↦ by fin_cases i <;> decide
  dims_le_n := fun i ↦ by fin_cases i <;> decide

/-- Verification that `exampleGenerativeNetwork` has average hidden width `3` and is genuinely
nonlinear (`G(1, 1) + G(-1, -1) ≠ G((1, 1) + (-1, -1))`). -/
theorem exampleGenerativeNetwork_spec :
    exampleGenerativeNetwork.avgHiddenWidth = 3 ∧
    ∃ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      exampleGenerativeNetwork.eval (z₁ + z₂) ≠
        exampleGenerativeNetwork.eval z₁ + exampleGenerativeNetwork.eval z₂ := by
  refine ⟨by simp [exampleGenerativeNetwork], ?_⟩
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  refine ⟨z₁, z₂, fun heq ↦ ?_⟩
  have hsum : z₁ + z₂ = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [z₁, z₂]
  rw [hsum, exampleGenerativeNetwork.eval_zero] at heq
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)).ofLp 0 =
      (exampleGenerativeNetwork.eval z₁ + exampleGenerativeNetwork.eval z₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  let WL : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  have hz₁_0 : (exampleGenerativeNetwork.eval z₁).ofLp 0 = 1 := by
    have hmul : WL.mulVec z₁.ofLp = ![1, 1, 2] := by
      ext j
      fin_cases j <;> simp [WL, z₁, Matrix.mulVec, dotProduct]
      norm_num
    rw [GenerativeNetwork.ofLp_eval, exampleGenerativeNetwork.evalVec_succ,
      TauCeti.Probability.reluNet_succ, TauCeti.Probability.reluNet_zero]
    change (exampleGenerativeNetwork.weights 1).mulVec
      (TauCeti.Probability.reluVec (WL.mulVec z₁.ofLp)) ⟨0, by decide⟩ = 1
    rw [hmul]
    simp only [Matrix.mulVec, dotProduct]
    erw [Fin.sum_univ_three]
    simp [TauCeti.Probability.reluVec_apply, TauCeti.Probability.relu_def,
      exampleGenerativeNetwork]
  have hz₂_0 : (exampleGenerativeNetwork.eval z₂).ofLp 0 = 0 := by
    have hmul : WL.mulVec z₂.ofLp = ![-1, -1, -2] := by
      ext j
      fin_cases j <;> simp [WL, z₂, Matrix.mulVec, dotProduct]
      norm_num
    rw [GenerativeNetwork.ofLp_eval, exampleGenerativeNetwork.evalVec_succ,
      TauCeti.Probability.reluNet_succ, TauCeti.Probability.reluNet_zero]
    change (exampleGenerativeNetwork.weights 1).mulVec
      (TauCeti.Probability.reluVec (WL.mulVec z₂.ofLp)) ⟨0, by decide⟩ = 0
    rw [hmul]
    simp only [Matrix.mulVec, dotProduct]
    erw [Fin.sum_univ_three]
    simp [TauCeti.Probability.reluVec_apply, TauCeti.Probability.relu_def,
      exampleGenerativeNetwork]
  rw [PiLp.zero_apply, PiLp.add_apply, hz₁_0, hz₂_0] at h0
  norm_num at h0

/-- **Sharpness counterexample at `k = n, d = 2`**: when `k = n` and `d = 2` (so undersampling
`2 * k ≤ n` fails), `k * (d - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) > 0` while
`k * d * Real.log (n / k) = 0`. -/
theorem not_log_cone_count_le_undersampled_at_k_eq_n {k n : ℕ}
    (G : GenerativeNetwork k 2 n) (hkn : k = n) :
    0 < k * (2 - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) ∧
    k * 2 * Real.log ((n : ℝ) / k) = 0 ∧
    ¬ (k * (2 - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) ≤
        k * 2 * Real.log ((n : ℝ) / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr G.k_pos
  have havg_ge : (k : ℝ) ≤ G.avgHiddenWidth := G.k_le_avgHiddenWidth
  have hexp_gt : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have harg_gt : 1 < 2 * Real.exp 1 * G.avgHiddenWidth / k := by
    have h1 : (k : ℝ) < 2 * Real.exp 1 * G.avgHiddenWidth := by nlinarith
    exact (one_lt_div hk_pos).mpr h1
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) :=
    Real.log_pos harg_gt
  have hcast1 : ((k : ℝ) * (2 - 1)) = (k : ℝ) := by norm_num
  have hlhs_pos : 0 < k * (2 - 1) * Real.log (2 * Real.exp 1 * G.avgHiddenWidth / k) := by
    rw [hcast1]
    exact mul_pos hk_pos hlog_pos
  have hrhs_zero : k * 2 * Real.log ((n : ℝ) / k) = 0 := by
    subst hkn
    rw [div_self hk_pos.ne', Real.log_one, mul_zero]
  refine ⟨hlhs_pos, hrhs_zero, fun hle ↦ ?_⟩
  rw [hrhs_zero] at hle
  linarith

end ExpansionAndWitnesses

end Papers.arxiv_2310_04984
