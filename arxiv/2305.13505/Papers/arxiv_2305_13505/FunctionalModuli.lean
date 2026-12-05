module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent P. Baudier, Christian Rosendal,
   "Abstract embeddability ranks", arXiv:2305.13505, https://arxiv.org/abs/2305.13505, DOI:
   https://doi.org/10.1016/j.exmath.2024.125563. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Functional Moduli for Metric Embeddability

Formalizes Section 2.1 ("Functional moduli") of Baudier–Rosendal, *Abstract embeddability ranks*
(`arXiv:2305.13505`, `main.tex` lines 262–314): the discrete scale
set $\mathcal{Z}$ and rounding $t_-, t_+$, the Polish space $\mathcal{N}$, compression/expansion
moduli $\kappa_\phi, \omega_\phi$, the Borel classes $\mathcal{M}_{\mathrm{coarse}},
\mathcal{M}_{\mathrm{uniform}}, \mathcal{M}_{\mathrm{Lipschitz}}$, canonical equivalences, and
dense/coarsely dense extension theorems.

## Main declarations

- `Papers.arxiv_2305_13505.ScaleSet`, `Papers.arxiv_2305_13505.Scale`,
  `Papers.arxiv_2305_13505.Scale.ofNat`, `Papers.arxiv_2305_13505.Scale.invNat`,
  `Papers.arxiv_2305_13505.Scale.one`,
  `Papers.arxiv_2305_13505.Scale.pos`, `Papers.arxiv_2305_13505.instCountableScale`,
  `Papers.arxiv_2305_13505.instDiscreteTopologyScale`, `Papers.arxiv_2305_13505.Scale.floor`,
  `Papers.arxiv_2305_13505.Scale.ceil`, `Papers.arxiv_2305_13505.Scale.floor_le`,
  `Papers.arxiv_2305_13505.Scale.le_ceil`, `Papers.arxiv_2305_13505.Scale.le_floor_iff`,
  `Papers.arxiv_2305_13505.Scale.ceil_le_iff`, `Papers.arxiv_2305_13505.Scale.half_le_floor`,
  `Papers.arxiv_2305_13505.Scale.ceil_le_two_mul`, `Papers.arxiv_2305_13505.Scale.floor_mono`,
  `Papers.arxiv_2305_13505.Scale.ceil_mono`.
- `Papers.arxiv_2305_13505.ModulusSet`, `Papers.arxiv_2305_13505.Modulus`,
  `Papers.arxiv_2305_13505.isClosed_modulusSet`,
  `Papers.arxiv_2305_13505.instPolishSpaceModulus`,
  `Papers.arxiv_2305_13505.instStandardBorelSpaceModulus`.
- `Papers.arxiv_2305_13505.compressionModulus`, `Papers.arxiv_2305_13505.expansionModulus`,
  `Papers.arxiv_2305_13505.compressionModulus_lt_top_iff`,
  `Papers.arxiv_2305_13505.compressionModulus_le_dist_le_expansionModulus`,
  `Papers.arxiv_2305_13505.compressionModulus_le_of_le_dist`,
  `Papers.arxiv_2305_13505.dist_le_expansionModulus_of_dist_le`.
- `Papers.arxiv_2305_13505.coarseModuli`, `Papers.arxiv_2305_13505.uniformModuli`,
  `Papers.arxiv_2305_13505.lipschitzModuli`,
  `Papers.arxiv_2305_13505.measurableSet_coarseModuli`,
  `Papers.arxiv_2305_13505.measurableSet_uniformModuli`,
  `Papers.arxiv_2305_13505.measurableSet_lipschitzModuli`.
- `Papers.arxiv_2305_13505.IsCoarseEmbeddingMap`,
  `Papers.arxiv_2305_13505.IsUniformEmbeddingMap`,
  `Papers.arxiv_2305_13505.IsBiLipschitzEmbeddingMap`,
  `Papers.arxiv_2305_13505.isCoarseEmbeddingMap_iff_coarseSpace`,
  `Papers.arxiv_2305_13505.isUniformEmbeddingMap_iff_isUniformEmbedding`,
  `Papers.arxiv_2305_13505.isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith`,
  `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_of_coarselyDense`,
  `Papers.arxiv_2305_13505.exists_isUniformEmbeddingMap_of_dense`,
  `Papers.arxiv_2305_13505.exists_isBiLipschitzEmbeddingMap_of_dense`.

## Source correspondence

- `main.tex` (`arXiv:2305.13505`), Section 2.1 (`lines 262–314`):
  $\mathcal{Z}$ and $t_-, t_+$ (`lines 267, 287–291`), Polish space $\mathcal{N}$ (`lines 271–273`),
  $\kappa_\phi, \omega_\phi$ (`lines 275–296`), and $\mathcal{M}_{\mathrm{coarse}},
  \mathcal{M}_{\mathrm{uniform}}, \mathcal{M}_{\mathrm{Lipschitz}}$ (`lines 301–312, 460`).

## Formalization Notes

None for Section 2.1 (`lines 262–314`); `compressionModulus_le_dist_le_expansionModulus` makes
explicit the tacit condition $x \neq y$ (`0 < dist x y`), and dense uniform or bi-Lipschitz
extensions (`exists_isUniformEmbeddingMap_of_dense`, `exists_isBiLipschitzEmbeddingMap_of_dense`)
require `[CompleteSpace E]`.
-/

@[expose] public section
open Filter Function Metric Set Topology
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2305_13505
/-! ### Discrete Positive Scale Set $\mathcal{Z}$ -/
section Scale

/-- The discrete set $\mathcal{Z} = \{\dots, \tfrac{1}{3}, \tfrac{1}{2}, 1, 2, 3, \dots\} \subseteq
\mathbb{R}$. -/
def ScaleSet : Set ℝ :=
  {r : ℝ | (∃ n : ℕ, 0 < n ∧ r = (n : ℝ)) ∨ (∃ n : ℕ, 0 < n ∧ r = 1 / (n : ℝ))}
/-- Definitional unfolding of `ScaleSet`. -/
theorem scaleSet_def : ScaleSet =
    {r : ℝ | (∃ n : ℕ, 0 < n ∧ r = (n : ℝ)) ∨ (∃ n : ℕ, 0 < n ∧ r = 1 / (n : ℝ))} := rfl
/-- The canonical type of positive scales $\mathcal{Z}$, with linear order and subtype topology. -/
abbrev Scale : Type := ScaleSet
theorem mem_scaleSet_iff {r : ℝ} : r ∈ ScaleSet ↔
    (∃ n : ℕ, 0 < n ∧ r = (n : ℝ)) ∨ (∃ n : ℕ, 0 < n ∧ r = 1 / (n : ℝ)) := Iff.rfl
/-- Constructor for an integer scale `n ∈ Scale` (`0 < n`). -/
def Scale.ofNat (n : ℕ) (hn : 0 < n) : Scale := ⟨(n : ℝ), Or.inl ⟨n, hn, rfl⟩⟩
/-- Definitional unfolding of `Scale.ofNat`. -/
theorem Scale.ofNat_def (n : ℕ) (hn : 0 < n) :
    Scale.ofNat n hn = ⟨(n : ℝ), Or.inl ⟨n, hn, rfl⟩⟩ := rfl
@[simp, grind =] theorem Scale.coe_ofNat (n : ℕ) (hn : 0 < n) :
    (Scale.ofNat n hn : ℝ) = (n : ℝ) := rfl
/-- Constructor for a reciprocal scale `1 / n ∈ Scale` (`0 < n`). -/
noncomputable def Scale.invNat (n : ℕ) (hn : 0 < n) : Scale := ⟨1 / (n : ℝ), Or.inr ⟨n, hn, rfl⟩⟩
/-- Definitional unfolding of `Scale.invNat`. -/
theorem Scale.invNat_def (n : ℕ) (hn : 0 < n) :
    Scale.invNat n hn = ⟨1 / (n : ℝ), Or.inr ⟨n, hn, rfl⟩⟩ := rfl
@[simp, grind =] theorem Scale.coe_invNat (n : ℕ) (hn : 0 < n) :
    (Scale.invNat n hn : ℝ) = 1 / (n : ℝ) := rfl
/-- The unit scale `1 ∈ Scale`. -/
def Scale.one : Scale := Scale.ofNat 1 Nat.one_pos
@[simp, grind =] theorem Scale.coe_one : (Scale.one : ℝ) = 1 := by simp [Scale.one]
/-- `Scale` is inhabited by `Scale.one`. -/
instance instInhabitedScale : Inhabited Scale := ⟨Scale.one⟩
/-- The integer scale `1` equals the reciprocal scale `1 / 1`. -/
theorem Scale.ofNat_one_eq_invNat_one :
    Scale.ofNat 1 Nat.one_pos = Scale.invNat 1 Nat.one_pos := Subtype.ext (by norm_num)
/-- Every element of `Scale` is strictly positive as a real number. -/
theorem Scale.pos (r : Scale) : 0 < (r : ℝ) := by
  rcases r.2 with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ <;>
    [exact h ▸ Nat.cast_pos.mpr hn; exact h ▸ one_div_pos.mpr (Nat.cast_pos.mpr hn)]
theorem Scale.le_iff_coe {r s : Scale} : r ≤ s ↔ (r : ℝ) ≤ (s : ℝ) := Subtype.coe_le_coe
theorem Scale.lt_iff_coe {r s : Scale} : r < s ↔ (r : ℝ) < (s : ℝ) := Subtype.coe_lt_coe
/-- Every scale `r ≥ 1` has the form `Scale.ofNat n hn`. -/
theorem Scale.exists_ofNat_of_one_le {r : Scale} (hr : 1 ≤ (r : ℝ)) :
    ∃ n : ℕ, ∃ hn : 0 < n, r = Scale.ofNat n hn := by
  rcases r.2 with ⟨n, hn, h⟩ | ⟨n, hn, h⟩
  · exact ⟨n, hn, Subtype.ext h⟩
  · rw [h, one_le_div (Nat.cast_pos.mpr hn)] at hr
    have hle : n ≤ 1 := by exact_mod_cast hr
    have hn1 : n = 1 := by omega
    subst hn1; exact ⟨1, Nat.one_pos, Subtype.ext (by simpa using h)⟩
/-- Every scale `r ≤ 1` has the form `Scale.invNat n hn`. -/
theorem Scale.exists_invNat_of_le_one {r : Scale} (hr : (r : ℝ) ≤ 1) :
    ∃ n : ℕ, ∃ hn : 0 < n, r = Scale.invNat n hn := by
  rcases r.2 with ⟨n, hn, h⟩ | ⟨n, hn, h⟩
  · rw [h] at hr; have hle : n ≤ 1 := by exact_mod_cast hr
    have hn1 : n = 1 := by omega
    subst hn1; exact ⟨1, Nat.one_pos, Subtype.ext (by simpa using h)⟩
  · exact ⟨n, hn, Subtype.ext h⟩
/-- Every scale `r < 1` has the form `Scale.invNat n hn` with `2 ≤ n`. -/
theorem Scale.exists_invNat_of_lt_one {r : Scale} (hr : (r : ℝ) < 1) :
    ∃ n : ℕ, ∃ hn : 2 ≤ n, r = Scale.invNat n (by omega) := by
  obtain ⟨n, hn, rfl⟩ := Scale.exists_invNat_of_le_one hr.le
  have hlt : 1 < n := by
    by_contra! hle
    have hn1 : n = 1 := by omega
    subst hn1; simp at hr
  exact ⟨n, hlt, rfl⟩
/-- `ScaleSet` is countable in `ℝ`. -/
theorem countable_scaleSet : ScaleSet.Countable := by
  have hsub : ScaleSet ⊆
      Set.range (fun n : ℕ ↦ (n : ℝ)) ∪ Set.range (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    rintro r (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩) <;> [exact Or.inl ⟨n, rfl⟩; exact Or.inr ⟨n, rfl⟩]
  exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub
/-- `Scale` is countable. -/
instance instCountableScale : Countable Scale := countable_scaleSet.to_subtype

/-- `Scale` carries the discrete topology as a subspace of `ℝ`. -/
instance instDiscreteTopologyScale : DiscreteTopology Scale := by
  rw [discreteTopology_iff_isOpen_singleton]; intro r
  rcases lt_or_ge (r : ℝ) 1 with hr_lt | hr_ge
  · obtain ⟨n, hn2, rfl⟩ := Scale.exists_invNat_of_lt_one hr_lt
    let ε : ℝ := 1 / ((n : ℝ) * (n + 1))
    refine isOpen_induced_iff.mpr ⟨Metric.ball (1 / (n : ℝ)) ε, Metric.isOpen_ball, ?_⟩
    ext s; simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, Set.mem_singleton_iff]
    constructor
    · intro hs; have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h1 : (1 : ℝ) / n + ε < 1 := by
        rw [show (1 : ℝ) / n + ε = ((n : ℝ) + 2) / ((n : ℝ) * (n + 1)) by
          dsimp [ε]; field_simp; ring, div_lt_one (by positivity)]; nlinarith
      obtain ⟨k, _, hsk⟩ := @Scale.exists_invNat_of_lt_one s
        (by linarith [(abs_sub_lt_iff.mp hs).1])
      rw [hsk] at hs ⊢; simp only [Scale.coe_invNat] at hs
      have hkn : k = n := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
          have hgap : ε ≤ 1 / (k : ℝ) - 1 / (n : ℝ) := by
            have hstep : ε ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
              rw [show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * n) by
                field_simp; ring]
              exact one_div_le_one_div_of_le (mul_pos (by linarith) (by positivity)) (by nlinarith)
            exact hstep.trans (by gcongr; linarith)
          linarith [(abs_sub_lt_iff.mp hs).1]
        · have hn1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hgt
          have hgap : ε ≤ 1 / (n : ℝ) - 1 / (k : ℝ) := by
            rw [show ε = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) by dsimp [ε]; field_simp; ring]
            gcongr
          linarith [(abs_sub_lt_iff.mp hs).2]
      subst hkn; rfl
    · rintro rfl; simp only [Scale.coe_invNat, sub_self, abs_zero]; positivity
  · obtain ⟨n, hn, rfl⟩ := Scale.exists_ofNat_of_one_le hr_ge
    refine isOpen_induced_iff.mpr ⟨Metric.ball (n : ℝ) (1 / 2), Metric.isOpen_ball, ?_⟩
    ext s; simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, Set.mem_singleton_iff]
    refine ⟨fun hs ↦ ?_, fun h ↦ by subst h; norm_num⟩
    rcases s.2 with ⟨m, _, hm_eq⟩ | ⟨m, hm, hm_eq⟩
    · rw [hm_eq] at hs; have hdiff := abs_sub_lt_iff.mp (by simpa using hs : |(m : ℝ) - n| < 1 / 2)
      have h1 : m < n + 1 := by
        exact_mod_cast (by push_cast; linarith [hdiff.1] : (m : ℝ) < ((n + 1 : ℕ) : ℝ))
      have h2 : n < m + 1 := by
        exact_mod_cast (by push_cast; linarith [hdiff.2] : (n : ℝ) < ((m + 1 : ℕ) : ℝ))
      have hmn : m = n := by omega
      subst hmn; exact Subtype.ext hm_eq
    · rw [hm_eq] at hs
      have h2 : (n : ℝ) - 1 / (m : ℝ) < 1 / 2 := (abs_sub_lt_iff.mp (by simpa using hs)).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm_lt : m < 2 := by exact_mod_cast ((one_div_lt_one_div (by positivity)
        (by positivity)).mp (by linarith : 1 / 2 < 1 / (m : ℝ)))
      have hm1 : m = 1 := by omega
      subst hm1; have hn_lt : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
      have hn1' : n = 1 := by omega
      subst hn1'; exact Subtype.ext (by simpa using hm_eq)

/-- The largest scale $t_- \in \mathcal{Z}$ satisfying $t_- \le t$, for any $t > 0$. -/
noncomputable def Scale.floor (t : ℝ) (ht : 0 < t) : Scale :=
  if h1 : 1 ≤ t then Scale.ofNat ⌊t⌋₊ (Nat.floor_pos.mpr h1)
  else Scale.invNat ⌈1 / t⌉₊ (Nat.ceil_pos.mpr (one_div_pos.mpr ht))
/-- The smallest scale $t_+ \in \mathcal{Z}$ satisfying $t \le t_+$, for any $t > 0$. -/
noncomputable def Scale.ceil (t : ℝ) (ht : 0 < t) : Scale :=
  if h1 : 1 ≤ t then Scale.ofNat ⌈t⌉₊ (Nat.ceil_pos.mpr ht)
  else Scale.invNat ⌊1 / t⌋₊ (Nat.floor_pos.mpr (one_le_one_div ht (le_of_not_ge h1)))
/-- Definitional unfolding of `Scale.floor`. -/
theorem Scale.floor_def (t : ℝ) (ht : 0 < t) : Scale.floor t ht =
    if h1 : 1 ≤ t then Scale.ofNat ⌊t⌋₊ (Nat.floor_pos.mpr h1)
    else Scale.invNat ⌈1 / t⌉₊ (Nat.ceil_pos.mpr (one_div_pos.mpr ht)) := rfl
/-- Definitional unfolding of `Scale.ceil`. -/
theorem Scale.ceil_def (t : ℝ) (ht : 0 < t) : Scale.ceil t ht =
    if h1 : 1 ≤ t then Scale.ofNat ⌈t⌉₊ (Nat.ceil_pos.mpr ht)
    else Scale.invNat ⌊1 / t⌋₊ (Nat.floor_pos.mpr (one_le_one_div ht (le_of_not_ge h1))) := rfl
/-- `Scale.floor t ht` satisfies `(Scale.floor t ht : ℝ) ≤ t`. -/
theorem Scale.floor_le {t : ℝ} (ht : 0 < t) : (Scale.floor t ht : ℝ) ≤ t := by
  rw [Scale.floor_def]; split_ifs
  · exact Nat.floor_le ht.le
  · simp only [Scale.coe_invNat]
    exact (one_div_le_one_div_of_le (one_div_pos.mpr ht) (Nat.le_ceil _)).trans_eq
      (one_div_one_div t)
/-- `Scale.ceil t ht` satisfies `t ≤ (Scale.ceil t ht : ℝ)`. -/
theorem Scale.le_ceil {t : ℝ} (ht : 0 < t) : t ≤ (Scale.ceil t ht : ℝ) := by
  rw [Scale.ceil_def]; split_ifs with h1
  · exact Nat.le_ceil t
  · simp only [Scale.coe_invNat]
    exact (one_div_one_div t).symm.trans_le (one_div_le_one_div_of_le (Nat.cast_pos.mpr
      (Nat.floor_pos.mpr (one_le_one_div ht (le_of_not_ge h1))))
      (Nat.floor_le (one_div_pos.mpr ht).le))
/-- `Scale.floor t ht` is the greatest element of `Scale` bounded above by `t`. -/
theorem Scale.le_floor_iff {t : ℝ} (ht : 0 < t) {r : Scale} :
    r ≤ Scale.floor t ht ↔ (r : ℝ) ≤ t := by
  refine ⟨fun hr ↦ (Subtype.coe_le_coe.mpr hr).trans (Scale.floor_le ht), fun hr ↦ ?_⟩
  rw [Scale.le_iff_coe, Scale.floor_def]; split_ifs with h1
  · rcases lt_or_ge (r : ℝ) 1 with hr1 | hr1
    · simp only [Scale.coe_ofNat]; exact (hr1.trans_le (by exact_mod_cast Nat.floor_pos.mpr h1)).le
    · obtain ⟨k, _, rfl⟩ := Scale.exists_ofNat_of_one_le hr1
      simpa [Nat.le_floor_iff ht.le] using hr
  · obtain ⟨k, _, rfl⟩ := Scale.exists_invNat_of_lt_one (hr.trans_lt (lt_of_not_ge h1))
    simp only [Scale.coe_invNat] at hr ⊢
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr ht)))
      (by exact_mod_cast Nat.ceil_le.mpr ((one_div_le (by positivity) ht).mp hr))
/-- `Scale.ceil t ht` is the least element of `Scale` bounded below by `t`. -/
theorem Scale.ceil_le_iff {t : ℝ} (ht : 0 < t) {r : Scale} :
    Scale.ceil t ht ≤ r ↔ t ≤ (r : ℝ) := by
  refine ⟨fun hr ↦ (Scale.le_ceil ht).trans (Subtype.coe_le_coe.mpr hr), fun hr ↦ ?_⟩
  rw [Scale.le_iff_coe, Scale.ceil_def]; split_ifs with h1
  · obtain ⟨k, _, rfl⟩ := Scale.exists_ofNat_of_one_le (h1.trans hr); simpa [Nat.ceil_le] using hr
  · rcases le_or_gt 1 (r : ℝ) with hr1 | hr1
    · simp only [Scale.coe_invNat]
      have hfl : (1 : ℝ) ≤ ⌊1 / t⌋₊ :=
        by exact_mod_cast Nat.floor_pos.mpr (one_le_one_div ht (le_of_not_ge h1))
      exact ((div_le_one (by positivity)).mpr hfl).trans hr1
    · obtain ⟨k, _, rfl⟩ := Scale.exists_invNat_of_lt_one hr1; simp only [Scale.coe_invNat] at hr ⊢
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.le_floor ((le_one_div (by positivity) ht).mpr hr))
/-- For all `t > 0`, `t / 2 ≤ (Scale.floor t ht : ℝ)`. -/
theorem Scale.half_le_floor {t : ℝ} (ht : 0 < t) : t / 2 ≤ (Scale.floor t ht : ℝ) := by
  rw [Scale.floor_def]; split_ifs with h1
  · have hlt := Nat.lt_floor_add_one t
    have hfl : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.floor_pos.mpr h1
    simp only [Scale.coe_ofNat]; linarith
  · simp only [Scale.coe_invNat]
    have hinv := one_lt_one_div ht (lt_of_not_ge h1)
    have hlt := Nat.ceil_lt_add_one (one_div_pos.mpr ht).le
    have hceil : (⌈1 / t⌉₊ : ℝ) ≤ 2 / t := by
      have : 1 / t + 1 < 2 * (1 / t) := by linarith
      linarith [show 2 * (1 / t) = 2 / t by ring]
    exact (show t / 2 = 1 / (2 / t) by field_simp).trans_le
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr ht))) hceil)
/-- For all `t > 0`, `(Scale.ceil t ht : ℝ) ≤ 2 * t`. -/
theorem Scale.ceil_le_two_mul {t : ℝ} (ht : 0 < t) : (Scale.ceil t ht : ℝ) ≤ 2 * t := by
  rw [Scale.ceil_def]; split_ifs with h1
  · simp only [Scale.coe_ofNat]; linarith [Nat.ceil_lt_add_one ht.le]
  · simp only [Scale.coe_invNat]; have hlt := Nat.lt_floor_add_one (1 / t)
    have hfl : (1 : ℝ) ≤ ⌊1 / t⌋₊ :=
      by exact_mod_cast Nat.floor_pos.mpr (one_le_one_div ht (le_of_not_ge h1))
    exact (show 1 / (⌊1 / t⌋₊ : ℝ) = 2 / (2 * (⌊1 / t⌋₊ : ℝ)) by field_simp).trans_le
      ((div_le_div_of_nonneg_left zero_le_two (one_div_pos.mpr ht) (by linarith)).trans_eq
        (by field_simp))
/-- Monotonicity of `Scale.floor` on positive reals. -/
theorem Scale.floor_mono {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hle : t₁ ≤ t₂) :
    Scale.floor t₁ h₁ ≤ Scale.floor t₂ h₂ :=
  (Scale.le_floor_iff h₂).mpr ((Scale.floor_le h₁).trans hle)
/-- Monotonicity of `Scale.ceil` on positive reals. -/
theorem Scale.ceil_mono {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hle : t₁ ≤ t₂) :
    Scale.ceil t₁ h₁ ≤ Scale.ceil t₂ h₂ :=
  (Scale.ceil_le_iff h₁).mpr (hle.trans (Scale.le_ceil h₂))
/-- For all `t > 0`, `Scale.floor t ht ≤ Scale.ceil t ht`. -/
theorem Scale.floor_le_ceil {t : ℝ} (ht : 0 < t) : Scale.floor t ht ≤ Scale.ceil t ht :=
  Scale.le_iff_coe.mpr ((Scale.floor_le ht).trans (Scale.le_ceil ht))
@[simp] theorem Scale.floor_coe (r : Scale) : Scale.floor (r : ℝ) r.pos = r :=
  le_antisymm (Scale.le_iff_coe.mpr (Scale.floor_le r.pos)) ((Scale.le_floor_iff r.pos).mpr le_rfl)
@[simp] theorem Scale.ceil_coe (r : Scale) : Scale.ceil (r : ℝ) r.pos = r :=
  le_antisymm ((Scale.ceil_le_iff r.pos).mpr le_rfl) (Scale.le_iff_coe.mpr (Scale.le_ceil r.pos))
@[simp] theorem Scale.floor_one : Scale.floor 1 one_pos = Scale.one := by
  simpa only [Scale.coe_one] using Scale.floor_coe Scale.one
@[simp] theorem Scale.ceil_one : Scale.ceil 1 one_pos = Scale.one := by
  simpa only [Scale.coe_one] using Scale.ceil_coe Scale.one

end Scale

/-! ### Polish Space $\mathcal{N}$ of Non-Decreasing Moduli -/

section Modulus

/-- The closed subset $\mathcal{N} \subseteq [0, \infty]^{\mathcal{Z}}$ of non-decreasing maps
`Scale → ℝ≥0∞`. -/
def ModulusSet : Set (Scale → ℝ≥0∞) := {κ | Monotone κ}
/-- Definitional unfolding of `ModulusSet`. -/
theorem modulusSet_def : ModulusSet = {κ : Scale → ℝ≥0∞ | Monotone κ} := rfl
/-- The Polish space $\mathcal{N}$ of non-decreasing moduli $\kappa : \mathcal{Z} \to [0, \infty]$.
-/
abbrev Modulus : Type := ModulusSet
/-- Coercion from `Modulus` to functions `Scale → ℝ≥0∞`. -/
instance instCoeFunModulus : CoeFun Modulus (fun _ ↦ Scale → ℝ≥0∞) := ⟨Subtype.val⟩
/-- Extensionality for `Modulus`. -/
@[ext] theorem Modulus.ext {κ₁ κ₂ : Modulus} (h : ∀ r : Scale, κ₁.1 r = κ₂.1 r) : κ₁ = κ₂ :=
  Subtype.ext (funext h)
/-- Every modulus `κ : Modulus` is monotone on `Scale`. -/
theorem Modulus.monotone (κ : Modulus) : Monotone κ.1 := κ.2
/-- Pointwise monotonicity of a modulus `κ : Modulus`. -/
theorem Modulus.mono (κ : Modulus) {r s : Scale} (hrs : r ≤ s) : κ.1 r ≤ κ.1 s := κ.2 hrs
/-- `ModulusSet` is closed in the product space `Scale → ℝ≥0∞`. -/
theorem isClosed_modulusSet : IsClosed ModulusSet := by
  have heq : ModulusSet =
      ⋂ (r : Scale) (s : Scale) (_ : r ≤ s), {κ : Scale → ℝ≥0∞ | κ r ≤ κ s} := by
    ext κ; simp [ModulusSet, Monotone]
  rw [heq]; exact isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply r) (continuous_apply s)
/-- `Modulus` is a Polish space as a closed subspace of `Scale → ℝ≥0∞`. -/
instance instPolishSpaceModulus : PolishSpace Modulus := isClosed_modulusSet.polishSpace
/-- `Modulus` is a standard Borel space. -/
instance instStandardBorelSpaceModulus : StandardBorelSpace Modulus := inferInstance
/-- Evaluation of a modulus at a fixed scale `r` is continuous. -/
@[fun_prop] theorem continuous_eval_modulus (r : Scale) : Continuous (fun κ : Modulus ↦ κ.1 r) :=
  (continuous_apply r).comp continuous_subtype_val
/-- Evaluation of a modulus at a fixed scale `r` is Borel measurable. -/
@[fun_prop] theorem measurable_eval_modulus (r : Scale) : Measurable (fun κ : Modulus ↦ κ.1 r) :=
  (continuous_eval_modulus r).measurable

end Modulus

/-! ### Compression and Expansion Moduli $\kappa_\phi, \omega_\phi$ -/

section CompressionExpansion

variable {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]

/-- The **compression modulus** $\kappa_\phi \in \mathcal{N}$ of a map $\phi : X \to E$. -/
noncomputable def compressionModulus (φ : X → E) : Modulus where
  val r := ⨅ (x : X) (y : X) (_ : (r : ℝ) ≤ dist x y), ENNReal.ofReal (dist (φ x) (φ y))
  property _ _ hrs := le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦
    iInf₂_le_of_le x y (iInf_le_of_le ((Scale.le_iff_coe.mp hrs).trans hxy) le_rfl)
/-- Definitional unfolding of `compressionModulus`. -/
theorem compressionModulus_def (φ : X → E) (r : Scale) : (compressionModulus φ).1 r =
    ⨅ (x : X) (y : X) (_ : (r : ℝ) ≤ dist x y), ENNReal.ofReal (dist (φ x) (φ y)) := rfl
/-- `sInf` set characterization of `compressionModulus`. -/
theorem compressionModulus_eq_sInf (φ : X → E) (r : Scale) : (compressionModulus φ).1 r =
    sInf {t : ℝ≥0∞ | ∃ x y : X, (r : ℝ) ≤ dist x y ∧ t = ENNReal.ofReal (dist (φ x) (φ y))} := by
  rw [compressionModulus_def]; exact le_antisymm
    (le_sInf fun _ ⟨x, y, hxy, h⟩ ↦ h ▸ iInf₂_le_of_le x y (iInf_le_of_le hxy le_rfl))
    (le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦ sInf_le ⟨x, y, hxy, rfl⟩)
theorem le_compressionModulus_iff (φ : X → E) {r : Scale} {a : ℝ≥0∞} :
    a ≤ (compressionModulus φ).1 r ↔
      ∀ x y : X, (r : ℝ) ≤ dist x y → a ≤ ENNReal.ofReal (dist (φ x) (φ y)) := by
  simp [compressionModulus_def]
/-- Pointwise upper bound on `compressionModulus` from a pair at distance `≥ r`. -/
theorem compressionModulus_le_of_le_dist (φ : X → E) {r : Scale} {x y : X}
    (hxy : (r : ℝ) ≤ dist x y) :
    (compressionModulus φ).1 r ≤ ENNReal.ofReal (dist (φ x) (φ y)) := by
  rw [compressionModulus_def]; exact iInf₂_le_of_le x y (iInf_le_of_le hxy le_rfl)
/-- $\kappa_\phi(r) < \infty \iff \exists x, y \in X,\; d_X(x, y) \ge r$. -/
theorem compressionModulus_lt_top_iff (φ : X → E) (r : Scale) :
    (compressionModulus φ).1 r < ⊤ ↔ ∃ x y : X, (r : ℝ) ≤ dist x y := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, y, hxy⟩ ↦
    (compressionModulus_le_of_le_dist φ hxy).trans_lt ENNReal.ofReal_lt_top⟩
  by_contra hno; push Not at hno; exact hlt.ne (by rw [compressionModulus_def]; simp [hno])
/-- The **expansion modulus** $\omega_\phi \in \mathcal{N}$ of a map $\phi : X \to E$. -/
noncomputable def expansionModulus (φ : X → E) : Modulus where
  val r := ⨆ (x : X) (y : X) (_ : dist x y ≤ (r : ℝ)), ENNReal.ofReal (dist (φ x) (φ y))
  property _ _ hrs := iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦
    le_iSup₂_of_le x y (le_iSup_of_le (hxy.trans (Scale.le_iff_coe.mp hrs)) le_rfl)
/-- Definitional unfolding of `expansionModulus`. -/
theorem expansionModulus_def (φ : X → E) (r : Scale) : (expansionModulus φ).1 r =
    ⨆ (x : X) (y : X) (_ : dist x y ≤ (r : ℝ)), ENNReal.ofReal (dist (φ x) (φ y)) := rfl
/-- `sSup` set characterization of `expansionModulus`. -/
theorem expansionModulus_eq_sSup (φ : X → E) (r : Scale) : (expansionModulus φ).1 r =
    sSup {t : ℝ≥0∞ | ∃ x y : X, dist x y ≤ (r : ℝ) ∧ t = ENNReal.ofReal (dist (φ x) (φ y))} := by
  rw [expansionModulus_def]; exact le_antisymm
    (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ le_sSup ⟨x, y, hxy, rfl⟩)
    (sSup_le fun _ ⟨x, y, hxy, h⟩ ↦ h ▸ le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl))
theorem expansionModulus_le_iff (φ : X → E) {r : Scale} {a : ℝ≥0∞} :
    (expansionModulus φ).1 r ≤ a ↔
      ∀ x y : X, dist x y ≤ (r : ℝ) → ENNReal.ofReal (dist (φ x) (φ y)) ≤ a := by
  simp [expansionModulus_def]
/-- Pointwise lower bound on `expansionModulus` from a pair at distance `≤ r`. -/
theorem dist_le_expansionModulus_of_dist_le (φ : X → E) {r : Scale} {x y : X}
    (hxy : dist x y ≤ (r : ℝ)) :
    ENNReal.ofReal (dist (φ x) (φ y)) ≤ (expansionModulus φ).1 r := by
  rw [expansionModulus_def]; exact le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)
/-- Two-sided modulus bound whenever `0 < dist x y`. -/
theorem compressionModulus_le_dist_le_expansionModulus_of_pos (φ : X → E) {x y : X}
    (hpos : 0 < dist x y) :
    (compressionModulus φ).1 (Scale.floor (dist x y) hpos) ≤ ENNReal.ofReal (dist (φ x) (φ y)) ∧
      ENNReal.ofReal (dist (φ x) (φ y)) ≤
        (expansionModulus φ).1 (Scale.ceil (dist x y) hpos) :=
  ⟨compressionModulus_le_of_le_dist φ (Scale.floor_le hpos),
    dist_le_expansionModulus_of_dist_le φ (Scale.le_ceil hpos)⟩

end CompressionExpansion

section CompressionExpansionMetric

/-- Two-sided modulus bound $\kappa_\phi(d(x, y)_-) \le d(\phi(x), \phi(y)) \le
\omega_\phi(d(x, y)_+)$ for distinct points $x \neq y$ in a metric space. -/
theorem compressionModulus_le_dist_le_expansionModulus {X E : Type*} [MetricSpace X]
    [PseudoMetricSpace E] (φ : X → E) {x y : X} (hxy : x ≠ y) :
    (compressionModulus φ).1 (Scale.floor (dist x y) (dist_pos.mpr hxy)) ≤
        ENNReal.ofReal (dist (φ x) (φ y)) ∧
      ENNReal.ofReal (dist (φ x) (φ y)) ≤
        (expansionModulus φ).1 (Scale.ceil (dist x y) (dist_pos.mpr hxy)) :=
  compressionModulus_le_dist_le_expansionModulus_of_pos φ (dist_pos.mpr hxy)

end CompressionExpansionMetric

/-! ### Borel Modulus Classes $\mathcal{M}_{\mathrm{coarse}}, \mathcal{M}_{\mathrm{uniform}},
\mathcal{M}_{\mathrm{Lipschitz}}$ -/

section ModulusClasses

private lemma exists_pos_ofReal_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
  let η : ℝ≥0∞ := min ε 1
  have hη_pos : η ≠ 0 := (lt_min hε zero_lt_one).ne'
  have hη_top : η ≠ ⊤ := (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη_pos hη_top), ?_⟩
  have hlt : ENNReal.ofReal (η.toReal / 2) < η := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hη_top]
    linarith [ENNReal.toReal_pos hη_pos hη_top]
  exact hlt.trans_le (min_le_left _ _)

/-- The modulus class $\mathcal{M}_{\mathrm{coarse}} \subseteq \mathcal{N} \times \mathcal{N}$. -/
def coarseModuli : Set (Modulus × Modulus) :=
  {p | (∀ r : Scale, p.2.1 r < ⊤) ∧
    Tendsto (fun n : ℕ ↦ p.1.1 (Scale.ofNat (n + 1) (Nat.succ_pos n))) atTop (nhds ⊤)}
/-- Definitional unfolding of `coarseModuli`. -/
theorem coarseModuli_def : coarseModuli = {p : Modulus × Modulus | (∀ r : Scale, p.2.1 r < ⊤) ∧
    Tendsto (fun n : ℕ ↦ p.1.1 (Scale.ofNat (n + 1) (Nat.succ_pos n))) atTop (nhds ⊤)} := rfl
theorem mem_coarseModuli_iff {p : Modulus × Modulus} :
    p ∈ coarseModuli ↔ (∀ r : Scale, p.2.1 r < ⊤) ∧
      Tendsto (fun n : ℕ ↦ p.1.1 (Scale.ofNat (n + 1) (Nat.succ_pos n))) atTop (nhds ⊤) := Iff.rfl

/-- The modulus class $\mathcal{M}_{\mathrm{uniform}} \subseteq \mathcal{N} \times \mathcal{N}$. -/
def uniformModuli : Set (Modulus × Modulus) :=
  {p | (∀ r : Scale, 0 < p.1.1 r) ∧
    Tendsto (fun n : ℕ ↦ p.2.1 (Scale.invNat (n + 1) (Nat.succ_pos n))) atTop (nhds 0)}
/-- Definitional unfolding of `uniformModuli`. -/
theorem uniformModuli_def : uniformModuli = {p : Modulus × Modulus | (∀ r : Scale, 0 < p.1.1 r) ∧
    Tendsto (fun n : ℕ ↦ p.2.1 (Scale.invNat (n + 1) (Nat.succ_pos n))) atTop (nhds 0)} := rfl
theorem mem_uniformModuli_iff {p : Modulus × Modulus} :
    p ∈ uniformModuli ↔ (∀ r : Scale, 0 < p.1.1 r) ∧
      Tendsto (fun n : ℕ ↦ p.2.1 (Scale.invNat (n + 1) (Nat.succ_pos n))) atTop (nhds 0) := Iff.rfl
/-- The modulus class $\mathcal{M}_{\mathrm{Lipschitz}} \subseteq \mathcal{N} \times
\mathcal{N}$. -/
def lipschitzModuli : Set (Modulus × Modulus) :=
  {p | ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ r : Scale, ENNReal.ofReal (c * (r : ℝ)) ≤ p.1.1 r ∧
      p.2.1 r ≤ ENNReal.ofReal (C * (r : ℝ))}
/-- Definitional unfolding of `lipschitzModuli`. -/
theorem lipschitzModuli_def :
    lipschitzModuli = {p : Modulus × Modulus | ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ r : Scale, ENNReal.ofReal (c * (r : ℝ)) ≤ p.1.1 r ∧
        p.2.1 r ≤ ENNReal.ofReal (C * (r : ℝ))} := rfl
theorem mem_lipschitzModuli_iff {p : Modulus × Modulus} :
    p ∈ lipschitzModuli ↔ ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ r : Scale, ENNReal.ofReal (c * (r : ℝ)) ≤ p.1.1 r ∧
        p.2.1 r ≤ ENNReal.ofReal (C * (r : ℝ)) := Iff.rfl

/-- `coarseModuli` is upward-closed in $\kappa$ and downward-closed in $\omega$. -/
theorem coarseModuli_mono {κ κ' ω ω' : Modulus} (h : (κ, ω) ∈ coarseModuli)
    (hκ : ∀ r : Scale, κ.1 r ≤ κ'.1 r) (hω : ∀ r : Scale, ω'.1 r ≤ ω.1 r) :
    (κ', ω') ∈ coarseModuli := by
  rcases h with ⟨hω_top, hκ_top⟩; refine ⟨fun r ↦ (hω r).trans_lt (hω_top r), ?_⟩
  rw [ENNReal.tendsto_nhds_top_iff_nat] at hκ_top ⊢
  exact fun n ↦ (hκ_top n).mono fun _ hm ↦ hm.trans_le (hκ _)
/-- `uniformModuli` is upward-closed in $\kappa$ and downward-closed in $\omega$. -/
theorem uniformModuli_mono {κ κ' ω ω' : Modulus} (h : (κ, ω) ∈ uniformModuli)
    (hκ : ∀ r : Scale, κ.1 r ≤ κ'.1 r) (hω : ∀ r : Scale, ω'.1 r ≤ ω.1 r) :
    (κ', ω') ∈ uniformModuli := by
  rcases h with ⟨hκ_pos, hω_zero⟩; refine ⟨fun r ↦ (hκ_pos r).trans_le (hκ r), ?_⟩
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff] at hω_zero ⊢
  exact fun ε hε ↦ (hω_zero ε hε).mono fun _ hm ↦ (hω _).trans_lt hm
/-- `lipschitzModuli` is upward-closed in $\kappa$ and downward-closed in $\omega$. -/
theorem lipschitzModuli_mono {κ κ' ω ω' : Modulus} (h : (κ, ω) ∈ lipschitzModuli)
    (hκ : ∀ r : Scale, κ.1 r ≤ κ'.1 r) (hω : ∀ r : Scale, ω'.1 r ≤ ω.1 r) :
    (κ', ω') ∈ lipschitzModuli := by
  rcases h with ⟨c, C, hc, hcC, hbd⟩
  exact ⟨c, C, hc, hcC, fun r ↦ ⟨(hbd r).1.trans (hκ r), (hω r).trans (hbd r).2⟩⟩
/-- Every Lipschitz modulus pair belongs to `uniformModuli`. -/
theorem lipschitzModuli_subset_uniformModuli : lipschitzModuli ⊆ uniformModuli := by
  rintro ⟨κ, ω⟩ ⟨c, C, hc, hcC, hbd⟩
  refine ⟨fun r ↦ (ENNReal.ofReal_pos.mpr (mul_pos hc r.pos)).trans_le (hbd r).1, ?_⟩
  have hC : 0 < C := hc.trans hcC
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_ofReal_lt hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos hC)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hCmul : C * (1 / ((n : ℝ) + 1)) < δ :=
    ((mul_le_mul_of_nonneg_left (by gcongr) hC.le).trans_lt
      (mul_lt_mul_of_pos_left hN hC)).trans_eq (mul_div_cancel₀ δ hC.ne')
  have hle := (hbd (Scale.invNat (n + 1) (Nat.succ_pos n))).2
  simp only [Scale.coe_invNat, Nat.cast_add, Nat.cast_one] at hle
  exact (hle.trans (ENNReal.ofReal_le_ofReal hCmul.le)).trans_lt hδ_lt
/-- Every Lipschitz modulus pair belongs to `coarseModuli`. -/
theorem lipschitzModuli_subset_coarseModuli : lipschitzModuli ⊆ coarseModuli := by
  rintro ⟨κ, ω⟩ ⟨c, C, hc, _, hbd⟩
  refine ⟨fun r ↦ (hbd r).2.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.tendsto_nhds_top_iff_nat]; intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / c)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hle := (hbd (Scale.ofNat (n + 1) (Nat.succ_pos n))).1
  simp only [Scale.coe_ofNat, Nat.cast_add, Nat.cast_one] at hle
  have hN' : ((M : ℝ) + 1) / c < (n : ℝ) + 1 :=
    hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
  have hM : (M : ℝ) + 1 < c * ((n : ℝ) + 1) := by linarith [(div_lt_iff₀ hc).mp hN']
  have hlt : (M : ℝ≥0∞) < ENNReal.ofReal (c * ((n : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_natCast M]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact hlt.trans_le hle
private lemma tendsto_nat_ofNat_top_iff (κ : Modulus) :
    Tendsto (fun n : ℕ ↦ κ.1 (Scale.ofNat (n + 1) (Nat.succ_pos n))) atTop (nhds ⊤) ↔
      ∀ M : ℕ, ∃ n : ℕ, (M : ℝ≥0∞) ≤ κ.1 (Scale.ofNat (n + 1) (Nat.succ_pos n)) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  refine ⟨fun h M ↦ let ⟨N, hN⟩ := eventually_atTop.mp (h M); ⟨N, (hN N le_rfl).le⟩,
    fun h M ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := h (M + 1)
  refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  have hscale : Scale.ofNat (n₀ + 1) (Nat.succ_pos n₀) ≤
      Scale.ofNat (n + 1) (Nat.succ_pos n) := by
    rw [Scale.le_iff_coe]; simp only [Scale.coe_ofNat]; exact_mod_cast Nat.succ_le_succ hn
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self M) : (M : ℝ≥0∞) < _).trans_le (hn₀.trans (κ.mono hscale))
private lemma tendsto_nat_invNat_zero_iff (ω : Modulus) :
    Tendsto (fun n : ℕ ↦ ω.1 (Scale.invNat (n + 1) (Nat.succ_pos n))) atTop (nhds 0) ↔
      ∀ k : ℕ, ∃ n : ℕ,
        ω.1 (Scale.invNat (n + 1) (Nat.succ_pos n)) ≤ 1 / ((k : ℝ≥0∞) + 1) := by
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff]
  refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hpos : (0 : ℝ≥0∞) < 1 / ((k : ℝ≥0∞) + 1) := ENNReal.div_pos one_ne_zero
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h _ hpos); exact ⟨N, (hN N le_rfl).le⟩
  · obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_ofReal_lt hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos; obtain ⟨n₀, hn₀⟩ := h k
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have hscale : Scale.invNat (n + 1) (Nat.succ_pos n) ≤
        Scale.invNat (n₀ + 1) (Nat.succ_pos n₀) := by
      rw [Scale.le_iff_coe]; simp only [Scale.coe_invNat, Nat.cast_add, Nat.cast_one]; gcongr
    have h1k : (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) < ε := by
      have hcast : (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; simp [ENNReal.ofReal_add]
      exact hcast ▸ ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hk).trans hδ_lt
    exact ((ω.mono hscale).trans hn₀).trans_lt h1k
/-- `coarseModuli` is a Borel measurable subset of `Modulus × Modulus`. -/
theorem measurableSet_coarseModuli : MeasurableSet coarseModuli := by
  have heq : coarseModuli = (⋂ r : Scale, {p : Modulus × Modulus | p.2.1 r < ⊤}) ∩
      (⋂ M : ℕ, ⋃ n : ℕ, {p : Modulus × Modulus |
        (M : ℝ≥0∞) ≤ p.1.1 (Scale.ofNat (n + 1) (Nat.succ_pos n))}) := by
    ext p; simp only [mem_coarseModuli_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, tendsto_nat_ofNat_top_iff]
  rw [heq]; exact MeasurableSet.inter (MeasurableSet.iInter fun r ↦
      measurableSet_lt ((measurable_eval_modulus r).comp measurable_snd) measurable_const)
    (MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const
      ((measurable_eval_modulus (Scale.ofNat (n + 1) (Nat.succ_pos n))).comp measurable_fst))
/-- `uniformModuli` is a Borel measurable subset of `Modulus × Modulus`. -/
theorem measurableSet_uniformModuli : MeasurableSet uniformModuli := by
  have heq : uniformModuli = (⋂ r : Scale, {p : Modulus × Modulus | 0 < p.1.1 r}) ∩
      (⋂ k : ℕ, ⋃ n : ℕ, {p : Modulus × Modulus |
        p.2.1 (Scale.invNat (n + 1) (Nat.succ_pos n)) ≤ 1 / ((k : ℝ≥0∞) + 1)}) := by
    ext p; simp only [mem_uniformModuli_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, tendsto_nat_invNat_zero_iff]
  rw [heq]; exact MeasurableSet.inter (MeasurableSet.iInter fun r ↦
      measurableSet_lt measurable_const ((measurable_eval_modulus r).comp measurable_fst))
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ measurableSet_le
      ((measurable_eval_modulus (Scale.invNat (n + 1) (Nat.succ_pos n))).comp measurable_snd)
      measurable_const)
/-- `lipschitzModuli` is a Borel measurable subset of `Modulus × Modulus`. -/
theorem measurableSet_lipschitzModuli : MeasurableSet lipschitzModuli := by
  let QPair : Type := {q : ℚ × ℚ // 0 < q.1 ∧ q.1 < q.2}
  have heq : lipschitzModuli = ⋃ q : QPair, ⋂ r : Scale,
      {p : Modulus × Modulus | ENNReal.ofReal ((q.1.1 : ℝ) * (r : ℝ)) ≤ p.1.1 r} ∩
        {p : Modulus × Modulus | p.2.1 r ≤ ENNReal.ofReal ((q.1.2 : ℝ) * (r : ℝ))} := by
    ext p; simp only [mem_lipschitzModuli_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨c, C, hc, hcC, hbd⟩ ↦ ?_, fun ⟨⟨⟨q₁, q₂⟩, hq₁, hq₁₂⟩, hbd⟩ ↦
      ⟨(q₁ : ℝ), (q₂ : ℝ), by exact_mod_cast hq₁, by exact_mod_cast hq₁₂, hbd⟩⟩
    obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn hc
    obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (lt_add_one C)
    refine ⟨⟨(q₁, q₂), by exact_mod_cast hq₁_pos,
        by exact_mod_cast hq₁_lt.trans (hcC.trans hq₂_gt)⟩, fun r ↦ ?_⟩
    have hr_pos : 0 < (r : ℝ) := r.pos
    exact ⟨(ENNReal.ofReal_le_ofReal (by nlinarith)).trans (hbd r).1,
      (hbd r).2.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  rw [heq]; exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iInter fun r ↦ MeasurableSet.inter
    (measurableSet_le measurable_const ((measurable_eval_modulus r).comp measurable_fst))
    (measurableSet_le ((measurable_eval_modulus r).comp measurable_snd) measurable_const)

end ModulusClasses
/-! ### Embedding Definitions and Canonical Equivalences -/
section EmbeddingsPseudo
variable {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]

/-- A map $\phi : X \to E$ is a **coarse embedding** if $(\kappa_\phi, \omega_\phi) \in
\mathcal{M}_{\mathrm{coarse}}$. -/
def IsCoarseEmbeddingMap (φ : X → E) : Prop :=
  (compressionModulus φ, expansionModulus φ) ∈ coarseModuli
/-- Definitional unfolding of `IsCoarseEmbeddingMap`. -/
theorem isCoarseEmbeddingMap_def (φ : X → E) :
    IsCoarseEmbeddingMap φ ↔ (compressionModulus φ, expansionModulus φ) ∈ coarseModuli := Iff.rfl
theorem isCoarseEmbeddingMap_iff (φ : X → E) :
    IsCoarseEmbeddingMap φ ↔ (∀ r : Scale, (expansionModulus φ).1 r < ⊤) ∧
      Tendsto (fun n : ℕ ↦ (compressionModulus φ).1 (Scale.ofNat (n + 1) (Nat.succ_pos n)))
        atTop (nhds ⊤) := Iff.rfl
/-- A map $\phi : X \to E$ is a **uniform embedding** if $(\kappa_\phi, \omega_\phi) \in
\mathcal{M}_{\mathrm{uniform}}$. -/
def IsUniformEmbeddingMap (φ : X → E) : Prop :=
  (compressionModulus φ, expansionModulus φ) ∈ uniformModuli
/-- Definitional unfolding of `IsUniformEmbeddingMap`. -/
theorem isUniformEmbeddingMap_def (φ : X → E) :
    IsUniformEmbeddingMap φ ↔ (compressionModulus φ, expansionModulus φ) ∈ uniformModuli := Iff.rfl
theorem isUniformEmbeddingMap_iff (φ : X → E) :
    IsUniformEmbeddingMap φ ↔ (∀ r : Scale, 0 < (compressionModulus φ).1 r) ∧
      Tendsto (fun n : ℕ ↦ (expansionModulus φ).1 (Scale.invNat (n + 1) (Nat.succ_pos n)))
        atTop (nhds 0) := Iff.rfl
/-- A map $\phi : X \to E$ is a **bi-Lipschitz embedding** if $(\kappa_\phi, \omega_\phi) \in
\mathcal{M}_{\mathrm{Lipschitz}}$. -/
def IsBiLipschitzEmbeddingMap (φ : X → E) : Prop :=
  (compressionModulus φ, expansionModulus φ) ∈ lipschitzModuli
/-- Definitional unfolding of `IsBiLipschitzEmbeddingMap`. -/
theorem isBiLipschitzEmbeddingMap_def (φ : X → E) :
    IsBiLipschitzEmbeddingMap φ ↔ (compressionModulus φ, expansionModulus φ) ∈ lipschitzModuli :=
  Iff.rfl
theorem isBiLipschitzEmbeddingMap_iff (φ : X → E) :
    IsBiLipschitzEmbeddingMap φ ↔ ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ r : Scale, ENNReal.ofReal (c * (r : ℝ)) ≤ (compressionModulus φ).1 r ∧
        (expansionModulus φ).1 r ≤ ENNReal.ofReal (C * (r : ℝ)) := Iff.rfl
/-- `IsCoarseEmbeddingMap` from upper/lower bounds by a pair in `coarseModuli`. -/
theorem isCoarseEmbeddingMap_of_modulus_bounds {φ : X → E} {κ ω : Modulus}
    (hmod : (κ, ω) ∈ coarseModuli) (hκ : ∀ r : Scale, κ.1 r ≤ (compressionModulus φ).1 r)
    (hω : ∀ r : Scale, (expansionModulus φ).1 r ≤ ω.1 r) : IsCoarseEmbeddingMap φ :=
  coarseModuli_mono hmod hκ hω
/-- `IsUniformEmbeddingMap` from upper/lower bounds by a pair in `uniformModuli`. -/
theorem isUniformEmbeddingMap_of_modulus_bounds {φ : X → E} {κ ω : Modulus}
    (hmod : (κ, ω) ∈ uniformModuli) (hκ : ∀ r : Scale, κ.1 r ≤ (compressionModulus φ).1 r)
    (hω : ∀ r : Scale, (expansionModulus φ).1 r ≤ ω.1 r) : IsUniformEmbeddingMap φ :=
  uniformModuli_mono hmod hκ hω
/-- `IsBiLipschitzEmbeddingMap` from upper/lower bounds by a pair in `lipschitzModuli`. -/
theorem isBiLipschitzEmbeddingMap_of_modulus_bounds {φ : X → E} {κ ω : Modulus}
    (hmod : (κ, ω) ∈ lipschitzModuli) (hκ : ∀ r : Scale, κ.1 r ≤ (compressionModulus φ).1 r)
    (hω : ∀ r : Scale, (expansionModulus φ).1 r ≤ ω.1 r) : IsBiLipschitzEmbeddingMap φ :=
  lipschitzModuli_mono hmod hκ hω
/-- Every bi-Lipschitz embedding is a uniform embedding. -/
theorem IsBiLipschitzEmbeddingMap.isUniformEmbeddingMap {φ : X → E}
    (hφ : IsBiLipschitzEmbeddingMap φ) : IsUniformEmbeddingMap φ :=
  lipschitzModuli_subset_uniformModuli hφ
/-- Every bi-Lipschitz embedding is a coarse embedding. -/
theorem IsBiLipschitzEmbeddingMap.isCoarseEmbeddingMap {φ : X → E}
    (hφ : IsBiLipschitzEmbeddingMap φ) : IsCoarseEmbeddingMap φ :=
  lipschitzModuli_subset_coarseModuli hφ

/-- Equivalence between `IsCoarseEmbeddingMap` and `CoarseSpace.IsCoarseEmbedding` under
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarseEmbeddingMap_iff_coarseSpace {φ : X → E} :
    IsCoarseEmbeddingMap φ ↔
      @CoarseSpace.IsCoarseEmbedding X E
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace E) φ := by
  rw [CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff, isCoarseEmbeddingMap_iff]
  refine ⟨fun ⟨hω_top, hκ_top⟩ ↦ ?_, fun ⟨ρ₁, ρ₂, hρ₁, hρ₂, hρ₁_top, hbd⟩ ↦ ?_⟩
  · let ρ₁ : ℝ → ℝ := fun t ↦ if ht : 1 ≤ t then
      (min ((compressionModulus φ).1 (Scale.floor t (by linarith)))
        (ENNReal.ofReal t)).toReal else 0
    let ρ₂ : ℝ → ℝ := fun t ↦
      ((expansionModulus φ).1 (Scale.ceil (max t 1) (by positivity))).toReal
    refine ⟨ρ₁, ρ₂, fun t₁ t₂ ht ↦ ?_, fun t₁ t₂ ht ↦ ?_, ?_, fun x x' ↦ ⟨?_, ?_⟩⟩
    · dsimp [ρ₁]; split_ifs with h1 h2 h2
      · exact ENNReal.toReal_mono (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
          (min_le_min ((compressionModulus φ).mono
            (Scale.floor_mono (by linarith) (by linarith) ht)) (ENNReal.ofReal_le_ofReal ht))
      · exact absurd (h1.trans ht) h2
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · dsimp [ρ₂]; exact ENNReal.toReal_mono (hω_top _).ne ((expansionModulus φ).mono
        (Scale.ceil_mono (by positivity) (by positivity) (max_le_max_right 1 ht)))
    · rw [tendsto_atTop_atTop]; intro M; let K : ℕ := ⌈max M 0⌉₊
      rw [ENNReal.tendsto_nhds_top_iff_nat] at hκ_top
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hκ_top K)
      refine ⟨max ((N : ℝ) + 1) (K : ℝ), fun t ht ↦ ?_⟩
      have h1 : 1 ≤ t := (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ N + 1).trans
        ((le_max_left _ _).trans ht)
      have hfl : Scale.ofNat (N + 1) (Nat.succ_pos N) ≤ Scale.floor t (by linarith) := by
        rw [Scale.le_floor_iff (by linarith), Scale.coe_ofNat]; push_cast
        exact (le_max_left _ _).trans ht
      have hK_le : (K : ℝ≥0∞) ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_natCast K]
        exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans ht)
      have htoReal : (K : ℝ) ≤ ρ₁ t := by
        dsimp [ρ₁]; split_ifs; simpa using ENNReal.toReal_mono
          (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
          (le_min ((hN N le_rfl).le.trans ((compressionModulus φ).mono hfl)) hK_le)
      exact ((le_max_left M 0).trans (Nat.le_ceil _)).trans htoReal
    · dsimp [ρ₁]; split_ifs
      · simpa [ENNReal.toReal_ofReal (dist_nonneg (x := φ x) (y := φ x'))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans
            (compressionModulus_le_of_le_dist φ (Scale.floor_le (by linarith))))
      · exact dist_nonneg
    · dsimp [ρ₂]; simpa [ENNReal.toReal_ofReal (dist_nonneg (x := φ x) (y := φ x'))] using
        ENNReal.toReal_mono (hω_top _).ne (dist_le_expansionModulus_of_dist_le φ
          ((le_max_left (dist x x') 1).trans (Scale.le_ceil (by positivity))))
  · refine ⟨fun r ↦ ((expansionModulus_le_iff φ).mpr fun x y hxy ↦
        ENNReal.ofReal_le_ofReal ((hbd x y).2.trans (hρ₂ hxy))).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    rw [ENNReal.tendsto_nhds_top_iff_nat]; intro M
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hρ₁_top ((M : ℝ) + 1)
    obtain ⟨N, hN⟩ := exists_nat_gt T; refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hρ_ge := hT ((n : ℝ) + 1) (hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
    have hκ_ge : ENNReal.ofReal ((M : ℝ) + 1) ≤
        (compressionModulus φ).1 (Scale.ofNat (n + 1) (Nat.succ_pos n)) := by
      rw [le_compressionModulus_iff]; intro x y hxy
      simp only [Scale.coe_ofNat, Nat.cast_add, Nat.cast_one] at hxy
      exact ENNReal.ofReal_le_ofReal ((hρ_ge.trans (hρ₁ hxy)).trans (hbd x y).1)
    exact ((by rw [← ENNReal.ofReal_natCast M]; exact (ENNReal.ofReal_lt_ofReal_iff
      (by positivity)).mpr (by linarith) : (M : ℝ≥0∞) < _)).trans_le hκ_ge

/-- Equivalence between `IsBiLipschitzEmbeddingMap` and `∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ φ`.
-/
theorem isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith {φ : X → E} :
    IsBiLipschitzEmbeddingMap φ ↔ ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ φ := by
  rw [isBiLipschitzEmbeddingMap_iff]; simp only [biLipschitzWith_iff_dist]
  constructor
  · rintro ⟨c, C, hc, hcC, hbd⟩; have hC : 0 < C := hc.trans hcC
    let K₁ : ℝ≥0 := ⟨2 / c, by positivity⟩; let K₂ : ℝ≥0 := ⟨2 * C, by positivity⟩
    refine ⟨K₁, K₂, fun x y ↦ ?_⟩
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hzero | hpos
    · have hd0 : dist x y = 0 := hzero.symm
      have hφ0 : dist (φ x) (φ y) = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos
          (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hC)
        let r : Scale := Scale.invNat (n + 1) (Nat.succ_pos n)
        have hle := (dist_le_expansionModulus_of_dist_le φ (by rw [hd0]; exact r.pos.le)).trans
          (hbd r).2
        rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le r.pos.le)] at hle
        have hlt : C * (r : ℝ) < dist (φ x) (φ y) := by
          simp only [r, Scale.coe_invNat, Nat.cast_add, Nat.cast_one]
          exact (mul_lt_mul_of_pos_left hn hC).trans_eq (mul_div_cancel₀ _ hC.ne')
        linarith
      rw [hd0, hφ0]; simp
    · have hlo := (hbd (Scale.floor (dist x y) hpos)).1.trans
        (compressionModulus_le_of_le_dist φ (Scale.floor_le hpos))
      rw [ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hlo
      have hlo_half : (c / 2) * dist x y ≤ dist (φ x) (φ y) := calc
        (c / 2) * dist x y = c * (dist x y / 2) := by ring
        _ ≤ c * (Scale.floor (dist x y) hpos : ℝ) :=
          mul_le_mul_of_nonneg_left (Scale.half_le_floor hpos) hc.le
        _ ≤ dist (φ x) (φ y) := hlo
      have hhi := (dist_le_expansionModulus_of_dist_le φ (Scale.le_ceil hpos)).trans
        (hbd (Scale.ceil (dist x y) hpos)).2
      rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Scale.ceil (dist x y) hpos).pos.le)]
        at hhi
      have heq1 : dist x y = (K₁ : ℝ) * ((c / 2) * dist x y) := by
        change dist x y = (2 / c) * ((c / 2) * dist x y); field_simp
      have heq2 : C * (2 * dist x y) = (K₂ : ℝ) * dist x y := by
        change C * (2 * dist x y) = (2 * C) * dist x y; ring
      exact ⟨heq1.trans_le (mul_le_mul_of_nonneg_left hlo_half K₁.coe_nonneg),
        hhi.trans ((mul_le_mul_of_nonneg_left (Scale.ceil_le_two_mul hpos) hC.le).trans_eq heq2)⟩
  · rintro ⟨K₁, K₂, hbd⟩; let c : ℝ := 1 / (2 * ((K₁ : ℝ) + 1)); let C : ℝ := (K₂ : ℝ) + 1
    have hK₁ : (0 : ℝ) ≤ K₁ := K₁.coe_nonneg; have hK₂ : (0 : ℝ) ≤ K₂ := K₂.coe_nonneg
    have hc_lt_C : c < C := by
      have : c ≤ 1 / 2 := by dsimp [c]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      dsimp [C]; linarith
    refine ⟨c, C, by positivity, hc_lt_C, fun r ↦ ⟨?_, ?_⟩⟩
    · rw [le_compressionModulus_iff]; intro x y hxy; apply ENNReal.ofReal_le_ofReal
      calc c * (r : ℝ) ≤ (1 / ((K₁ : ℝ) + 1)) * dist x y := mul_le_mul
            (one_div_le_one_div_of_le (by positivity) (by linarith)) hxy r.pos.le (by positivity)
        _ ≤ (1 / ((K₁ : ℝ) + 1)) * ((K₁ : ℝ) * dist (φ x) (φ y)) :=
          mul_le_mul_of_nonneg_left (hbd x y).1 (by positivity)
        _ = ((K₁ : ℝ) / ((K₁ : ℝ) + 1)) * dist (φ x) (φ y) := by ring
        _ ≤ 1 * dist (φ x) (φ y) := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (by linarith) (by positivity)) dist_nonneg
        _ = dist (φ x) (φ y) := one_mul _
    · rw [expansionModulus_le_iff]; intro x y hxy; apply ENNReal.ofReal_le_ofReal
      exact (hbd x y).2.trans ((mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        dist_nonneg).trans (mul_le_mul_of_nonneg_left hxy (by positivity)))

/-- Composition of coarse embeddings is a coarse embedding. -/
theorem IsCoarseEmbeddingMap.comp {Z : Type*} [PseudoMetricSpace Z] {ψ : E → Z} {φ : X → E}
    (hψ : IsCoarseEmbeddingMap ψ) (hφ : IsCoarseEmbeddingMap φ) :
    IsCoarseEmbeddingMap (ψ ∘ φ) :=
  isCoarseEmbeddingMap_iff_coarseSpace.mpr <| @CoarseSpace.IsCoarseEmbedding.comp X E Z
    (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace E)
    (CoarseSpace.ofPseudoMetricSpace Z) ψ φ
    (isCoarseEmbeddingMap_iff_coarseSpace.mp hψ) (isCoarseEmbeddingMap_iff_coarseSpace.mp hφ)
/-- Composition of bi-Lipschitz embeddings is a bi-Lipschitz embedding. -/
theorem IsBiLipschitzEmbeddingMap.comp {Z : Type*} [PseudoMetricSpace Z] {ψ : E → Z} {φ : X → E}
    (hψ : IsBiLipschitzEmbeddingMap ψ) (hφ : IsBiLipschitzEmbeddingMap φ) :
    IsBiLipschitzEmbeddingMap (ψ ∘ φ) := by
  obtain ⟨L₁, L₂, hL⟩ := isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mp hψ
  obtain ⟨K₁, K₂, hK⟩ := isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mp hφ
  exact isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr ⟨K₁ * L₁, L₂ * K₂, hL.comp hK⟩
/-- Subtype inclusion `Subtype.val : S → X` is a bi-Lipschitz embedding. -/
theorem isBiLipschitzEmbeddingMap_subtypeVal (S : Set X) :
    IsBiLipschitzEmbeddingMap (Subtype.val : S → X) :=
  isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr
    ⟨1, 1, isometry_subtype_coe.biLipschitzWith⟩
/-- Subtype inclusion `Subtype.val : S → X` is a coarse embedding. -/
theorem isCoarseEmbeddingMap_subtypeVal (S : Set X) :
    IsCoarseEmbeddingMap (Subtype.val : S → X) :=
  (isBiLipschitzEmbeddingMap_subtypeVal S).isCoarseEmbeddingMap

/-- A coarse embedding defined on a coarsely dense subset `S ⊆ X` extends to a coarse embedding
`X → E` (requiring no completeness of `E`). -/
theorem exists_isCoarseEmbeddingMap_of_coarselyDense {S : Set X} {R : ℝ}
    (hS : ∀ x : X, ∃ s ∈ S, dist x s ≤ R) {φ : S → E} (hφ : IsCoarseEmbeddingMap φ) :
    ∃ ψ : X → E, (∀ s : S, ψ s.1 = φ s) ∧ IsCoarseEmbeddingMap ψ := by
  classical
  let p : X → S := fun x ↦
    if hx : x ∈ S then ⟨x, hx⟩ else ⟨Classical.choose (hS x), (Classical.choose_spec (hS x)).1⟩
  have hp_dist : ∀ x : X, dist x (p x).1 ≤ max R 0 := fun x ↦ by
    dsimp [p]; split_ifs
    · simp
    · exact (Classical.choose_spec (hS x)).2.trans (le_max_left R 0)
  have hp_coarse : IsCoarseEmbeddingMap p := by
    rw [isCoarseEmbeddingMap_iff_coarseSpace, CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff]
    let C : ℝ := 2 * max R 0
    refine ⟨fun t ↦ t - C, fun t ↦ t + C, fun _ _ h ↦ sub_le_sub_right h C,
      fun _ _ h ↦ add_le_add_left h C, tendsto_atTop_add_const_right _ (-C) tendsto_id,
      fun x y ↦ ⟨?_, ?_⟩⟩
    · have h1 : dist x y ≤ dist x (p x).1 + dist (p x) (p y) + dist (p y).1 y :=
        dist_triangle4 x (p x).1 (p y).1 y
      have hpy : dist (p y).1 y ≤ max R 0 := by rw [dist_comm]; exact hp_dist y
      have := hp_dist x; dsimp [C]; linarith
    · have h1 : dist (p x) (p y) ≤ dist (p x).1 x + dist x y + dist y (p y).1 :=
        dist_triangle4 (p x).1 x y (p y).1
      have hpx : dist (p x).1 x ≤ max R 0 := by rw [dist_comm]; exact hp_dist x
      have := hp_dist y; dsimp [C]; linarith
  refine ⟨φ ∘ p, fun s ↦ ?_, hφ.comp hp_coarse⟩
  change φ (p s.1) = φ s; simp only [p, s.2, ↓reduceDIte]

/-- A coarse embedding defined on a dense subset `S ⊆ X` extends to a coarse embedding `X → E`
(requiring no completeness of `E`). -/
theorem exists_isCoarseEmbeddingMap_of_dense {S : Set X} (hS : Dense S) {φ : S → E}
    (hφ : IsCoarseEmbeddingMap φ) :
    ∃ ψ : X → E, (∀ s : S, ψ s.1 = φ s) ∧ IsCoarseEmbeddingMap ψ :=
  exists_isCoarseEmbeddingMap_of_coarselyDense (R := 1) (fun x ↦
    let ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp (hS x) 1 one_pos; ⟨s, hs, hd.le⟩) hφ
end EmbeddingsPseudo

section EmbeddingsUniform
variable {X E : Type*} [MetricSpace X] [PseudoMetricSpace E]

/-- Equivalence between `IsUniformEmbeddingMap` and Mathlib's `IsUniformEmbedding` on metric
spaces. -/
theorem isUniformEmbeddingMap_iff_isUniformEmbedding {φ : X → E} :
    IsUniformEmbeddingMap φ ↔ IsUniformEmbedding φ := by
  rw [isUniformEmbedding_iff_isUniformInducing, Metric.isUniformInducing_iff,
    Metric.uniformContinuous_iff, isUniformEmbeddingMap_iff]
  constructor
  · rintro ⟨hκ, hω⟩; refine ⟨fun ε hε ↦ ?_, fun δ hδ ↦ ?_⟩
    · rw [ENNReal.nhds_zero_basis.tendsto_right_iff] at hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hω (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
      refine ⟨1 / ((N : ℝ) + 1), by positivity, fun {a b} hab ↦ ?_⟩
      have hle := dist_le_expansionModulus_of_dist_le φ
        (r := Scale.invNat (N + 1) (Nat.succ_pos N))
        (by simpa [Scale.coe_invNat, Nat.cast_add, Nat.cast_one] using hab.le)
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hle.trans_lt (hN N le_rfl))
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      let r : Scale := Scale.invNat (N + 1) (Nat.succ_pos N)
      obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_ofReal_lt (hκ r)
      refine ⟨ε, hε_pos, fun {a b} hφ ↦ ?_⟩; by_contra! hge
      have hle := compressionModulus_le_of_le_dist φ
        ((show (r : ℝ) < δ by simpa [r] using hN).le.trans hge)
      exact absurd (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hφ))
        (not_lt_of_ge hε_lt.le)
  · rintro ⟨huc, hrefl⟩; refine ⟨fun r ↦ ?_, ?_⟩
    · obtain ⟨ε, hε, hε_impl⟩ := hrefl (r : ℝ) r.pos
      have hle : ENNReal.ofReal ε ≤ (compressionModulus φ).1 r := by
        rw [le_compressionModulus_iff]; intro a b hab; apply ENNReal.ofReal_le_ofReal
        by_contra! hlt; exact absurd (hε_impl hlt) (not_lt_of_ge hab)
      exact (ENNReal.ofReal_pos.mpr hε).trans_le hle
    · rw [ENNReal.nhds_zero_basis.tendsto_right_iff]; intro η hη
      obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_ofReal_lt hη
      obtain ⟨δ, hδ, hδ_impl⟩ := huc ε hε_pos; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine eventually_atTop.mpr ⟨N, fun n _ ↦ ?_⟩
      have hle : (expansionModulus φ).1 (Scale.invNat (n + 1) (Nat.succ_pos n)) ≤
          ENNReal.ofReal ε := by
        rw [expansionModulus_le_iff]; intro a b hab
        simp only [Scale.coe_invNat, Nat.cast_add, Nat.cast_one] at hab
        exact ENNReal.ofReal_le_ofReal (hδ_impl (hab.trans_lt
          ((by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans_lt hN))).le
      exact hle.trans_lt hε_lt

/-- Subtype inclusion `Subtype.val : S → X` is a uniform embedding. -/
theorem isUniformEmbeddingMap_subtypeVal (S : Set X) :
    IsUniformEmbeddingMap (Subtype.val : S → X) :=
  (isBiLipschitzEmbeddingMap_subtypeVal S).isUniformEmbeddingMap
end EmbeddingsUniform

section EmbeddingsUniformComp
/-- Composition of uniform embeddings is a uniform embedding. -/
theorem IsUniformEmbeddingMap.comp {X E Z : Type*} [MetricSpace X] [MetricSpace E]
    [PseudoMetricSpace Z] {ψ : E → Z} {φ : X → E}
    (hψ : IsUniformEmbeddingMap ψ) (hφ : IsUniformEmbeddingMap φ) :
    IsUniformEmbeddingMap (ψ ∘ φ) :=
  isUniformEmbeddingMap_iff_isUniformEmbedding.mpr <|
    (isUniformEmbeddingMap_iff_isUniformEmbedding.mp hψ).comp
      (isUniformEmbeddingMap_iff_isUniformEmbedding.mp hφ)
end EmbeddingsUniformComp

section EmbeddingsDenseHelper
private lemma exists_dense_close {X E : Type*} [MetricSpace X] [PseudoMetricSpace E] {S : Set X}
    (hS : Dense S) {ψ : X → E} (hψ : Continuous ψ) (x : X) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ a : S, dist x a.1 < δ ∧ dist (ψ x) (ψ a.1) < ε := by
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hψ.continuousAt ε hε
  obtain ⟨a, haS, ha_dist⟩ := Metric.mem_closure_iff.mp (hS x) (min δ η) (lt_min hδ hη)
  refine ⟨⟨a, haS⟩, ha_dist.trans_le (min_le_left _ _), ?_⟩
  rw [dist_comm]; exact hη_ball (by rw [dist_comm]; exact ha_dist.trans_le (min_le_right _ _))
end EmbeddingsDenseHelper

section EmbeddingsDenseComplete
variable {X E : Type*} [MetricSpace X] [MetricSpace E] [CompleteSpace E]

/-- A uniform embedding defined on a dense subset `S ⊆ X` into a complete metric space `E` extends
continuously to a uniform embedding `X → E`. -/
theorem exists_isUniformEmbeddingMap_of_dense {S : Set X} (hS : Dense S) {φ : S → E}
    (hφ : IsUniformEmbeddingMap φ) :
    ∃ ψ : X → E, (∀ s : S, ψ s.1 = φ s) ∧ IsUniformEmbeddingMap ψ := by
  have hφ_emb := isUniformEmbeddingMap_iff_isUniformEmbedding.mp hφ
  have hφ_uc := hφ_emb.uniformContinuous; let ψ : X → E := hS.extend φ
  have hψ_ext : ∀ s : S, ψ s.1 = φ s := fun s ↦ hS.extend_of_ind hφ_uc s
  have hψ_uc : UniformContinuous ψ := hS.uniformContinuous_extend hφ_uc
  have hψ_ind : IsUniformInducing ψ := by
    rw [Metric.isUniformInducing_iff]; refine ⟨hψ_uc, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, _, hε_impl⟩ := (Metric.isUniformInducing_iff.mp hφ_emb.isUniformInducing).2
      (δ / 3) (by positivity)
    refine ⟨ε / 3, by positivity, fun {x y} hxy ↦ ?_⟩
    obtain ⟨a, ha_dist, ha_close⟩ := exists_dense_close hS hψ_uc.continuous x
      (by positivity : 0 < δ / 3) (by positivity : 0 < ε / 3)
    obtain ⟨b, hb_dist, hb_close⟩ := exists_dense_close hS hψ_uc.continuous y
      (by positivity : 0 < δ / 3) (by positivity : 0 < ε / 3)
    have hab : dist a.1 b.1 < δ / 3 := hε_impl <| by
      rw [← hψ_ext a, ← hψ_ext b]; have htri := dist_triangle4 (ψ a.1) (ψ x) (ψ y) (ψ b.1)
      rw [dist_comm (ψ a.1) (ψ x)] at htri; linarith
    have htri := dist_triangle4 x a.1 b.1 y; rw [dist_comm b.1 y] at htri; linarith
  exact ⟨ψ, hψ_ext, isUniformEmbeddingMap_iff_isUniformEmbedding.mpr
    (isUniformEmbedding_iff_isUniformInducing.mpr hψ_ind)⟩
/-- A bi-Lipschitz embedding defined on a dense subset `S ⊆ X` into a complete metric space `E`
extends continuously to a bi-Lipschitz embedding `X → E`. -/
theorem exists_isBiLipschitzEmbeddingMap_of_dense {S : Set X} (hS : Dense S) {φ : S → E}
    (hφ : IsBiLipschitzEmbeddingMap φ) :
    ∃ ψ : X → E, (∀ s : S, ψ s.1 = φ s) ∧ IsBiLipschitzEmbeddingMap ψ := by
  obtain ⟨K₁, K₂, hK⟩ := isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mp hφ
  let ψ : X → E := hS.extend φ
  have hψ_ext : ∀ s : S, ψ s.1 = φ s := fun s ↦ hS.extend_of_ind hK.uniformContinuous s
  have hψ_on : BiLipschitzOnWith K₁ K₂ ψ S := by
    rw [biLipschitzOnWith_iff_dist]; intro x hx y hy
    simpa only [hψ_ext ⟨x, hx⟩, hψ_ext ⟨y, hy⟩, Subtype.dist_eq] using
      (biLipschitzWith_iff_dist.mp hK) ⟨x, hx⟩ ⟨y, hy⟩
  have hψ_cl := hψ_on.closure
    (hS.uniformContinuous_extend hK.uniformContinuous).continuous.continuousOn
  rw [hS.closure_eq, biLipschitzOnWith_univ] at hψ_cl
  exact ⟨ψ, hψ_ext, isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr ⟨K₁, K₂, hψ_cl⟩⟩
end EmbeddingsDenseComplete

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Positive witness: `id : ℝ → ℝ` is a bi-Lipschitz (hence uniform and coarse) embedding. -/
theorem isBiLipschitzEmbeddingMap_id_real : IsBiLipschitzEmbeddingMap (id : ℝ → ℝ) :=
  isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr ⟨1, 1, BiLipschitzWith.id⟩
/-- Positive witness: `Int.cast : ℤ → ℝ` is a coarse embedding. -/
theorem isCoarseEmbeddingMap_intCast_real : IsCoarseEmbeddingMap (Int.cast : ℤ → ℝ) :=
  isCoarseEmbeddingMap_iff_coarseSpace.mpr <| @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding ℤ ℝ
    (CoarseSpace.ofPseudoMetricSpace ℤ) (CoarseSpace.ofPseudoMetricSpace ℝ) _
    CoarseSpace.isCoarseEquiv_intCast_real
/-- Positive witness: `x ↦ (⌊x⌋ : ℝ)` is a coarse embedding of `ℝ` into `ℝ`. -/
theorem isCoarseEmbeddingMap_floor_real : IsCoarseEmbeddingMap (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  rw [isCoarseEmbeddingMap_iff_coarseSpace]
  exact (@CoarseSpace.IsCoarselyClose.isCoarseEmbedding_iff ℝ ℝ
    (CoarseSpace.ofPseudoMetricSpace ℝ) (CoarseSpace.ofPseudoMetricSpace ℝ)
    _ _ CoarseSpace.isCoarselyClose_intCast_floor_id_real).mpr
    (@CoarseSpace.IsCoarseEmbedding.id ℝ (CoarseSpace.ofPseudoMetricSpace ℝ))
/-- Separation witness: `x ↦ (⌊x⌋ : ℝ)` is not a uniform embedding (hence not bi-Lipschitz). -/
theorem not_isUniformEmbeddingMap_floor_real :
    ¬ IsUniformEmbeddingMap (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := fun h ↦ by
  have heq : (0 : ℝ) = 1 / 2 := (isUniformEmbeddingMap_iff_isUniformEmbedding.mp h).injective
    (by norm_num)
  norm_num at heq
/-- Positive witness: integer cubing `n ↦ n ^ 3 : ℤ → ℤ` is a uniform embedding. -/
theorem isUniformEmbeddingMap_cube_int : IsUniformEmbeddingMap (fun n : ℤ ↦ n ^ 3) := by
  rw [isUniformEmbeddingMap_iff_isUniformEmbedding]
  refine isUniformEmbedding_iff_isUniformInducing.mpr (Metric.isUniformInducing_iff.mpr ⟨?_, ?_⟩)
  · exact Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨1 / 2, by norm_num, fun {a b} hab ↦ by
      rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hab
      have hlt : |a - b| < 1 := by exact_mod_cast (by linarith : ((|a - b| : ℤ) : ℝ) < 1)
      have heq : a = b := by cases abs_lt.mp hlt; omega
      subst heq; simpa using hε⟩
  · intro δ hδ; refine ⟨1, one_pos, fun {a b} hab ↦ ?_⟩
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hab
    have hlt : |a ^ 3 - b ^ 3| < 1 := by exact_mod_cast hab
    have hcube : a ^ 3 = b ^ 3 := by cases abs_lt.mp hlt; omega
    have heq : a = b := Odd.pow_injective ⟨1, rfl⟩ hcube
    subst heq; simpa using hδ
/-- Separation witness: integer cubing `n ↦ n ^ 3 : ℤ → ℤ` is not a coarse embedding. -/
theorem not_isCoarseEmbeddingMap_cube_int : ¬ IsCoarseEmbeddingMap (fun n : ℤ ↦ n ^ 3) := fun h ↦
  CoarseSpace.not_isBornologous_pow_three_int <| @CoarseSpace.IsCoarseEmbedding.isBornologous ℤ ℤ
    (CoarseSpace.ofPseudoMetricSpace ℤ) (CoarseSpace.ofPseudoMetricSpace ℤ) _
    (isCoarseEmbeddingMap_iff_coarseSpace.mp h)
end Witnesses
end Papers.arxiv_2305_13505
end
