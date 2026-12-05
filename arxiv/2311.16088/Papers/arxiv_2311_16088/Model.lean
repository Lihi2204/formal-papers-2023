module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# Long-Range First-Passage Percolation on the Discrete Torus: Model and Geometry

This module formalizes in Lean with standard Lean axioms the geometric, graph-theoretic, metric,
and probabilistic foundations of long-range first-passage percolation on the discrete torus
from Remco van der Hofstad and Bas Lodewijks, *Long-range first-passage percolation on the
torus*, `arXiv:2311.16088`:

1. **Discrete torus and coset `L^p` norm**: `DiscreteTorus d m := Fin d → ZMod m`, `torusVolume`,
   `torusCoset`, `torusMinLift`, and `torusNorm` with closed-form evaluation and norm laws.
2. **Complete graph, weighted self-avoiding paths, and transmission times**: `TorusGraph`,
   `TorusEdge`, `edgeNorm`, `edgeWeight`, `pairWeight`, `pathWeight`, `subsetTransmissionTime`,
   `transmissionTime`, and translation equivariance `translateEdge`.
3. **Scaling rate sum and subset rate bounds**: `torusRateSum`, `exists_subset_rate_sum_bound`,
   and `exists_torusRateSum_bounds`.
4. **Metric balls, discovery times, flooding time, diameter, and canonical probability space**:
   `fppBall`, `discoveryTime`, `floodingTime`, `fppDiameter`, `IsIidRateOneExp`,
   `IsUniformDistinctPair`, `CanonicalSampleSpace`, and `canonicalMeasure`.

## Main declarations

* `Papers.«arxiv-2311.16088».DiscreteTorus`, `Papers.«arxiv-2311.16088».torusNorm`
* `Papers.«arxiv-2311.16088».TorusGraph`, `Papers.«arxiv-2311.16088».TorusEdge`,
  `Papers.«arxiv-2311.16088».edgeNorm`, `Papers.«arxiv-2311.16088».edgeWeight`,
  `Papers.«arxiv-2311.16088».pathWeight`, `Papers.«arxiv-2311.16088».transmissionTime`,
  `Papers.«arxiv-2311.16088».subsetTransmissionTime`, `Papers.«arxiv-2311.16088».translateEdge`
* `Papers.«arxiv-2311.16088».torusRateSum`,
  `Papers.«arxiv-2311.16088».exists_subset_rate_sum_bound`,
  `Papers.«arxiv-2311.16088».exists_torusRateSum_bounds`
* `Papers.«arxiv-2311.16088».fppBall`, `Papers.«arxiv-2311.16088».discoveryTime`,
  `Papers.«arxiv-2311.16088».floodingTime`, `Papers.«arxiv-2311.16088».fppDiameter`,
  `Papers.«arxiv-2311.16088».IsIidRateOneExp`, `Papers.«arxiv-2311.16088».IsUniformDistinctPair`,
  `Papers.«arxiv-2311.16088».CanonicalSampleSpace`, `Papers.«arxiv-2311.16088».canonicalMeasure`

## Source correspondence

* Section 1.1–1.2 (`sec-model`, `sec-main`): discrete torus, coset `p`-norm, complete graph, edge
  weights `T_e = ‖e‖^α E_e`, transmission time `X_{u,v}` (formalized with `edgeWeight` `T_e`),
  rate sum `R_n`, flooding time, and diameter.
* Section 2.1–2.2 (`sec:birth`, `sec-growth-rate-CTBP`): subset rate bounds, metric balls `B_v(t)`,
  and vertex discovery times `τ_k`.
-/

public section

open scoped ENNReal NNReal
open Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_16088

/-! ### 1. Discrete Torus and Coset `p`-Norm -/

/-- The discrete `d`-dimensional torus of side length `m`, modeled as `Fin d → ZMod m`. -/
abbrev DiscreteTorus (d m : ℕ) : Type := Fin d → ZMod m

/-- The total number of vertices `m ^ d` of the `d`-dimensional torus of side length `m`. -/
def torusVolume (d m : ℕ) : ℕ := m ^ d

theorem torusVolume_def (d m : ℕ) : torusVolume d m = m ^ d := by rfl

@[simp, grind =] theorem torusVolume_eq (d m : ℕ) : torusVolume d m = m ^ d := by rfl

theorem card_discreteTorus (d m : ℕ) [NeZero m] : Fintype.card (DiscreteTorus d m) = m ^ d := by
  simp [DiscreteTorus, ZMod.card]

theorem nontrivial_discreteTorus {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    Nontrivial (DiscreteTorus d m) := by
  have : NeZero m := ⟨by omega⟩
  exact Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_discreteTorus]; exact one_lt_pow₀ (by omega) (by omega))

/-- The coset in `ℤ^d` of integer vectors projecting modulo `m` to `u : DiscreteTorus d m`. -/
def torusCoset {d m : ℕ} (u : DiscreteTorus d m) : Set (Fin d → ℤ) :=
  {x | ∀ i, (x i : ZMod m) = u i}

theorem torusCoset_def {d m : ℕ} (u : DiscreteTorus d m) :
    torusCoset u = {x | ∀ i, (x i : ZMod m) = u i} := by rfl

@[simp, grind =] theorem mem_torusCoset {d m : ℕ} {u : DiscreteTorus d m} {x : Fin d → ℤ} :
    x ∈ torusCoset u ↔ ∀ i, (x i : ZMod m) = u i := by rfl

/-- Canonical representative in `(-m/2, m/2]^d ∩ ℤ^d` of a torus vertex `u`. -/
def torusMinLift {d m : ℕ} (u : DiscreteTorus d m) : Fin d → ℤ := fun i ↦ (u i).valMinAbs

theorem torusMinLift_def {d m : ℕ} (u : DiscreteTorus d m) :
    torusMinLift u = fun i ↦ (u i).valMinAbs := by rfl

@[simp, grind =] theorem torusMinLift_apply {d m : ℕ} (u : DiscreteTorus d m) (i : Fin d) :
    torusMinLift u i = (u i).valMinAbs := by rfl

theorem torusMinLift_mem_torusCoset {d m : ℕ} (u : DiscreteTorus d m) :
    torusMinLift u ∈ torusCoset u := fun i ↦ ZMod.coe_valMinAbs (u i)

theorem torusCoset_nonempty {d m : ℕ} (u : DiscreteTorus d m) : (torusCoset u).Nonempty :=
  ⟨torusMinLift u, torusMinLift_mem_torusCoset u⟩

theorem torusMinLift_injective {d m : ℕ} : Function.Injective (torusMinLift (d := d) (m := m)) :=
  fun _ _ huv ↦ funext fun i ↦ ZMod.injective_valMinAbs (congr_fun huv i)

private instance instCountableDiscreteTorus (d m : ℕ) : Countable (DiscreteTorus d m) :=
  torusMinLift_injective.countable

theorem natAbs_torusMinLift_le_half {d m : ℕ} [NeZero m] (u : DiscreteTorus d m) (i : Fin d) :
    (torusMinLift u i).natAbs ≤ m / 2 := ZMod.natAbs_valMinAbs_le (u i)

theorem abs_torusMinLift_le_of_mem_torusCoset {d m : ℕ} [NeZero m] {u : DiscreteTorus d m}
    {x : Fin d → ℤ} (hx : x ∈ torusCoset u) (i : Fin d) : |torusMinLift u i| ≤ |x i| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_min_of_le_div_two m _ (x i)
    (by rw [torusMinLift_apply, ZMod.coe_valMinAbs, hx i]) (natAbs_torusMinLift_le_half u i))

/-- The torus `p`-norm `‖u‖_{\mathbb{T}_n^d, p} = \inf_{x \equiv u} ‖x‖_p`. -/
noncomputable def torusNorm {d m : ℕ} (p : ℝ≥0∞) (u : DiscreteTorus d m) : ℝ :=
  sInf ((fun x : Fin d → ℤ ↦ ‖WithLp.toLp p (fun i ↦ (x i : ℝ))‖) '' torusCoset u)

theorem torusNorm_def {d m : ℕ} (p : ℝ≥0∞) (u : DiscreteTorus d m) :
    torusNorm p u =
      sInf ((fun x : Fin d → ℤ ↦ ‖WithLp.toLp p (fun i ↦ (x i : ℝ))‖) '' torusCoset u) := by rfl

private theorem norm_toLp_nonneg_all {d : ℕ} (p : ℝ≥0∞) (f : Fin d → ℝ) :
    0 ≤ ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; positivity
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun i ↦ norm_nonneg (f i)
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

private theorem norm_toLp_mono {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Fin d → ℝ}
    (hfg : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖WithLp.toLp p f‖ ≤ ‖WithLp.toLp p g‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · simp
    · exact ciSup_mono (Finite.bddAbove_range _) hfg
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]; gcongr with i; exact hfg i

private theorem norm_toLp_neg_all {d : ℕ} (p : ℝ≥0∞) (f : Fin d → ℝ) :
    ‖WithLp.toLp p (fun i ↦ -f i)‖ = ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp <;>
    simp [PiLp.norm_eq_card, PiLp.norm_eq_ciSup, PiLp.norm_eq_sum, *]

private theorem torusNorm_nonneg_all {d m : ℕ} (p : ℝ≥0∞) (u : DiscreteTorus d m) :
    0 ≤ torusNorm p u :=
  le_csInf ((torusCoset_nonempty u).image _)
    (by rintro _ ⟨_, -, rfl⟩; exact norm_toLp_nonneg_all p _)

private theorem torusNorm_le_of_mem_coset {d m : ℕ} (p : ℝ≥0∞) {u : DiscreteTorus d m}
    {x : Fin d → ℤ} (hx : x ∈ torusCoset u) :
    torusNorm p u ≤ ‖WithLp.toLp p (fun i ↦ (x i : ℝ))‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_toLp_nonneg_all p _⟩ ⟨x, hx, rfl⟩

theorem torusNorm_eq_minLift {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : DiscreteTorus d m) :
    torusNorm p u = ‖WithLp.toLp p (fun i ↦ ((u i).valMinAbs : ℝ))‖ := by
  refine le_antisymm (torusNorm_le_of_mem_coset p (torusMinLift_mem_torusCoset u))
    (le_csInf ((torusCoset_nonempty u).image _) ?_)
  rintro _ ⟨x, hx, rfl⟩; refine norm_toLp_mono hp fun i ↦ ?_
  have habs : |(u i).valMinAbs| ≤ |x i| := by
    simpa [torusMinLift_apply] using abs_torusMinLift_le_of_mem_torusCoset hx i
  simpa only [Real.norm_eq_abs, ← Int.cast_abs, Int.cast_le] using habs

@[simp] theorem torusNorm_zero {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    torusNorm p (0 : DiscreteTorus d m) = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [torusNorm_eq_minLift hp]
  have hzero : (fun i : Fin d ↦ (((0 : DiscreteTorus d m) i).valMinAbs : ℝ)) = 0 := by ext; simp
  rw [hzero]; simp

@[simp] theorem torusNorm_neg {d m : ℕ} (p : ℝ≥0∞) (u : DiscreteTorus d m) :
    torusNorm p (-u) = torusNorm p u := by
  rw [torusNorm_def, torusNorm_def]; congr 1; ext r; constructor <;>
    (rintro ⟨x, hx, rfl⟩; refine ⟨-x, fun i ↦ by simp [hx i], ?_⟩;
     simpa [Int.cast_neg] using norm_toLp_neg_all p (fun i ↦ (x i : ℝ)))

theorem torusNorm_sub_comm {d m : ℕ} (p : ℝ≥0∞) (u v : DiscreteTorus d m) :
    torusNorm p (u - v) = torusNorm p (v - u) := by rw [← neg_sub v u, torusNorm_neg]

theorem torusNorm_nonneg {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (u : DiscreteTorus d m) :
    0 ≤ torusNorm p u := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [torusNorm_eq_minLift hp]; exact norm_nonneg _

theorem one_le_torusNorm_of_ne_zero {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : DiscreteTorus d m} (hu : u ≠ 0) : 1 ≤ torusNorm p u := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  have hval : (u i).valMinAbs ≠ 0 := fun h ↦ hi ((ZMod.valMinAbs_eq_zero (u i)).mp h)
  have hone : (1 : ℝ) ≤ ‖((u i).valMinAbs : ℝ)‖ := by
    rw [Real.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hval
  rw [torusNorm_eq_minLift hp]
  exact hone.trans (PiLp.norm_apply_le (WithLp.toLp p fun j ↦ ((u j).valMinAbs : ℝ)) i)

theorem torusNorm_pos_of_ne_zero {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : DiscreteTorus d m} (hu : u ≠ 0) : 0 < torusNorm p u :=
  zero_lt_one.trans_le (one_le_torusNorm_of_ne_zero hp hu)

@[simp] theorem torusNorm_eq_zero_iff {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : DiscreteTorus d m} : torusNorm p u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by by_contra hu; exact (torusNorm_pos_of_ne_zero hp hu).ne' h,
   fun h ↦ h ▸ torusNorm_zero hp⟩

theorem torusNorm_top_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (u : DiscreteTorus d m) :
    torusNorm ⊤ u ≤ torusNorm p u := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [torusNorm_eq_minLift le_top, torusNorm_eq_minLift hp, PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · simp
  · exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp p fun j ↦ ((u j).valMinAbs : ℝ)) i

theorem torusNorm_add_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : DiscreteTorus d m) :
    torusNorm p (u + v) ≤ torusNorm p u + torusNorm p v := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hmem : torusMinLift u + torusMinLift v ∈ torusCoset (u + v) := fun i ↦ by
    simp [ZMod.coe_valMinAbs]
  refine (torusNorm_le_of_mem_coset p hmem).trans ?_
  have heq : WithLp.toLp p (fun i ↦ (((torusMinLift u + torusMinLift v) i : ℤ) : ℝ)) =
      WithLp.toLp p (fun i ↦ ((u i).valMinAbs : ℝ)) +
        WithLp.toLp p (fun i ↦ ((v i).valMinAbs : ℝ)) := by ext i; simp [torusMinLift]
  rw [heq, torusNorm_eq_minLift hp u, torusNorm_eq_minLift hp v]; exact norm_add_le _ _

theorem torusNorm_le_dim_mul_side {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (u : DiscreteTorus d m) : torusNorm p u ≤ (d : ℝ) * (m : ℝ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [torusNorm_eq_minLift hp]
  have hsup : ‖(fun i : Fin d ↦ ((u i).valMinAbs : ℝ))‖ ≤ (m : ℝ) :=
    (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (ZMod.natAbs_valMinAbs_le (u i)).trans (Nat.div_le_self m 2)
  have hlip := (PiLp.lipschitzWith_toLp p (fun _ : Fin d ↦ ℝ)).dist_le_mul
    (fun i ↦ ((u i).valMinAbs : ℝ)) 0
  simp only [WithLp.toLp_zero, dist_zero_right, Fintype.card_fin, NNReal.coe_rpow,
    NNReal.coe_natCast] at hlip
  have hexp : (1 / p).toReal ≤ 1 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]; rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp) ENNReal.toReal_nonneg
  have hd_pow : (d : ℝ) ^ (1 / p).toReal ≤ (d : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hexp
  exact hlip.trans (mul_le_mul hd_pow hsup (norm_nonneg _) (Nat.cast_nonneg d))

/-! ### 2. Complete Graph, Edges, Weights, Self-Avoiding Paths, and Transmission Times -/

/-- The complete simple graph on the discrete torus `DiscreteTorus d m`. -/
abbrev TorusGraph (d m : ℕ) : SimpleGraph (DiscreteTorus d m) := ⊤

/-- The type of undirected edges of the complete graph `TorusGraph d m`. -/
abbrev TorusEdge (d m : ℕ) : Type := (TorusGraph d m).edgeSet

private instance instCountableTorusEdge (d m : ℕ) : Countable (TorusEdge d m) :=
  have hf : Function.Surjective (fun uv : DiscreteTorus d m × DiscreteTorus d m ↦ s(uv.1, uv.2)) :=
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have : Countable (Sym2 (DiscreteTorus d m)) := hf.countable
  Subtype.countable

/-- Constructs an undirected torus edge `{u, v}` from a proof `u ≠ v`. -/
def mkTorusEdge {d m : ℕ} {u v : DiscreteTorus d m} (h : u ≠ v) : TorusEdge d m :=
  ⟨s(u, v), by simpa using h⟩

@[simp] theorem mkTorusEdge_val {d m : ℕ} {u v : DiscreteTorus d m} (h : u ≠ v) :
    (mkTorusEdge h).1 = s(u, v) := by rfl

theorem mkTorusEdge_comm {d m : ℕ} {u v : DiscreteTorus d m} (h : u ≠ v) :
    mkTorusEdge (Ne.symm h) = mkTorusEdge h := Subtype.ext Sym2.eq_swap

/-- The spatial `p`-norm `‖e‖ = ‖u - v‖_{\mathbb{T}_n^d, p}` of an undirected edge `e = {u, v}`. -/
noncomputable def edgeNorm {d m : ℕ} (p : ℝ≥0∞) (e : TorusEdge d m) : ℝ :=
  Sym2.lift ⟨fun u v ↦ torusNorm p (u - v), fun u v ↦ torusNorm_sub_comm p u v⟩ e.1

theorem edgeNorm_def {d m : ℕ} (p : ℝ≥0∞) (e : TorusEdge d m) :
    edgeNorm p e =
      Sym2.lift ⟨fun u v ↦ torusNorm p (u - v), fun u v ↦ torusNorm_sub_comm p u v⟩ e.1 := by rfl

@[simp] theorem edgeNorm_mkTorusEdge {d m : ℕ} (p : ℝ≥0∞) {u v : DiscreteTorus d m} (h : u ≠ v) :
    edgeNorm p (mkTorusEdge h) = torusNorm p (u - v) := by rfl

private theorem edgeNorm_nonneg_all {d m : ℕ} (p : ℝ≥0∞) (e : TorusEdge d m) :
    0 ≤ edgeNorm p e := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v => exact torusNorm_nonneg_all p _

theorem one_le_edgeNorm {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (e : TorusEdge d m) :
    1 ≤ edgeNorm p e := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    exact one_le_torusNorm_of_ne_zero hp (sub_ne_zero.mpr (by simpa using he))

theorem edgeNorm_pos {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (e : TorusEdge d m) :
    0 < edgeNorm p e := zero_lt_one.trans_le (one_le_edgeNorm hp e)

theorem edgeNorm_le_dim_mul_side {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (e : TorusEdge d m) : edgeNorm p e ≤ (d : ℝ) * (m : ℝ) := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v =>
    exact torusNorm_le_dim_mul_side hp hd (u - v)

/-- The weighted passage time `T_e = ‖e‖_p ^ α * E_e` of an edge `e`. -/
noncomputable def edgeWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (e : TorusEdge d m) : ℝ := edgeNorm p e ^ α * E e

theorem edgeWeight_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (e : TorusEdge d m) : edgeWeight p α E e = edgeNorm p e ^ α * E e := by rfl

theorem edgeWeight_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    {e : TorusEdge d m} (hE : 0 ≤ E e) : 0 ≤ edgeWeight p α E e :=
  mul_nonneg (Real.rpow_nonneg (edgeNorm_nonneg_all p e) α) hE

theorem edgeWeight_pos {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {E : TorusEdge d m → ℝ} {e : TorusEdge d m} (hE : 0 < E e) : 0 < edgeWeight p α E e :=
  mul_pos (Real.rpow_pos_of_pos (edgeNorm_pos hp e) α) hE

/-- Direct edge weight between `u` and `v` (`0` if `u = v`, `edgeWeight` on `{u, v}` if `u ≠ v`). -/
noncomputable def pairWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) : ℝ :=
  if h : u = v then 0 else edgeWeight p α E (mkTorusEdge h)

theorem pairWeight_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) :
    pairWeight p α E u v = if h : u = v then 0 else edgeWeight p α E (mkTorusEdge h) := by rfl

@[simp] theorem pairWeight_self {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : DiscreteTorus d m) : pairWeight p α E u u = 0 := by simp [pairWeight]

theorem pairWeight_of_ne {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (h : u ≠ v) :
    pairWeight p α E u v = edgeWeight p α E (mkTorusEdge h) := by simp [pairWeight, h]

theorem pairWeight_comm {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) : pairWeight p α E u v = pairWeight p α E v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [pairWeight_of_ne p α E h, pairWeight_of_ne p α E (Ne.symm h), mkTorusEdge_comm]

theorem pairWeight_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (u v : DiscreteTorus d m) : 0 ≤ pairWeight p α E u v := by
  by_cases h : u = v
  · subst h; simp
  · rw [pairWeight_of_ne _ _ _ h]; exact edgeWeight_nonneg (hE _)

private theorem top_adj_of_ne {d m : ℕ} {u v : DiscreteTorus d m} (h : u ≠ v) :
    (TorusGraph d m).Adj u v := by simpa using h

/-- Every pair of vertices in the complete `TorusGraph d m` admits at least one simple path. -/
scoped instance instNonemptyTorusPath {d m : ℕ} (u v : DiscreteTorus d m) :
    Nonempty ((TorusGraph d m).Path u v) :=
  if h : u = v then ⟨h ▸ SimpleGraph.Path.nil⟩ else ⟨SimpleGraph.Path.singleton (top_adj_of_ne h)⟩

private noncomputable def walkWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (w : (TorusGraph d m).Walk u v) : ℝ :=
  (w.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum

/-- Total edge weight `∑_{e ∈ π} T_e` along a self-avoiding path `π` in `TorusGraph d m`. -/
noncomputable def pathWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) : ℝ :=
  (π.1.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum

theorem pathWeight_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) :
    pathWeight p α E π =
      (π.1.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum := by rfl

@[simp] theorem pathWeight_nil {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : DiscreteTorus d m) :
    pathWeight p α E (SimpleGraph.Path.nil : (TorusGraph d m).Path u u) = 0 := by simp [pathWeight]

theorem pathWeight_cons {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v w : DiscreteTorus d m} (h : (TorusGraph d m).Adj u v)
    (q : (TorusGraph d m).Walk v w) (hq : (SimpleGraph.Walk.cons h q).IsPath) :
    pathWeight p α E ⟨SimpleGraph.Walk.cons h q, hq⟩ =
      edgeWeight p α E (mkTorusEdge h.ne) + pathWeight p α E ⟨q, hq.of_cons⟩ := by
  unfold pathWeight; rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]; congr 1

@[simp] theorem pathWeight_singleton {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (h : (TorusGraph d m).Adj u v) :
    pathWeight p α E (SimpleGraph.Path.singleton h) = edgeWeight p α E (mkTorusEdge h.ne) := by
  unfold SimpleGraph.Path.singleton; rw [pathWeight_cons]
  have hnil : (⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :
      (TorusGraph d m).Path v v) = SimpleGraph.Path.nil := rfl
  rw [hnil, pathWeight_nil, add_zero]

@[simp] theorem pathWeight_reverse {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) :
    pathWeight p α E π.reverse = pathWeight p α E π := by
  unfold pathWeight
  change (π.1.reverse.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum =
    (π.1.darts.map fun δ ↦ edgeWeight p α E ⟨δ.edge, δ.edge_mem⟩).sum
  rw [SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 2; ext δ; simp [Function.comp_apply]

theorem pathWeight_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) :
    0 ≤ pathWeight p α E π :=
  List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, -, rfl⟩; exact edgeWeight_nonneg (hE _)

theorem continuous_pathWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) {u v : DiscreteTorus d m}
    (π : (TorusGraph d m).Path u v) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ pathWeight p α E π) := by
  unfold pathWeight; induction π.1.darts with
  | nil => simpa using continuous_const
  | cons δ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (continuous_apply ⟨δ.edge, δ.edge_mem⟩)).add ih

theorem measurable_pathWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) {u v : DiscreteTorus d m}
    (π : (TorusGraph d m).Path u v) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ pathWeight p α E π) :=
  (continuous_pathWeight p α π).measurable

private theorem sublist_map_sum_le {α : Type*} {l₁ l₂ : List α} (h : List.Sublist l₁ l₂)
    {f : α → ℝ} (hf : ∀ x ∈ l₂, 0 ≤ f x) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | @cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a List.mem_cons_self, ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]
  | @cons_cons _ _ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]

/-- The finite set of self-avoiding paths from `u` to `v` whose vertices lie in `S`. -/
def subsetPathsFinset {d m : ℕ} [NeZero m] (S : Finset (DiscreteTorus d m))
    (u v : DiscreteTorus d m) : Finset ((TorusGraph d m).Path u v) :=
  Finset.univ.filter fun π ↦ ∀ w ∈ π.1.support, w ∈ S

theorem subsetPathsFinset_nonempty {d m : ℕ} [NeZero m]
    {S : Finset (DiscreteTorus d m)} {u v : DiscreteTorus d m} (hu : u ∈ S) (hv : v ∈ S) :
    (subsetPathsFinset S u v).Nonempty :=
  if h : u = v then ⟨h ▸ SimpleGraph.Path.nil, by subst h; simp [subsetPathsFinset, hu]⟩
  else ⟨SimpleGraph.Path.singleton (top_adj_of_ne h),
    by simp [subsetPathsFinset, SimpleGraph.Path.singleton, hu, hv]⟩

/-- Transmission time between `u` and `v` using only self-avoiding paths whose vertices all belong
to `S` (defined to be `0` when `u ∉ S` or `v ∉ S` or `m = 0`). -/
noncomputable def subsetTransmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) : ℝ :=
  if hm : m = 0 then 0
  else
    let _ : NeZero m := ⟨hm⟩
    if hS : u ∈ S ∧ v ∈ S then
      (subsetPathsFinset S u v).inf' (subsetPathsFinset_nonempty hS.1 hS.2)
        (pathWeight p α E (u := u) (v := v))
    else 0

theorem subsetTransmissionTime_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) :
    subsetTransmissionTime p α E S u v =
      if hS : u ∈ S ∧ v ∈ S then
        (subsetPathsFinset S u v).inf' (subsetPathsFinset_nonempty hS.1 hS.2)
          (pathWeight p α E (u := u) (v := v))
      else 0 := by simp [subsetTransmissionTime, NeZero.ne m]

theorem subsetTransmissionTime_le_pathWeight {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (S : Finset (DiscreteTorus d m)) {u v : DiscreteTorus d m}
    {π : (TorusGraph d m).Path u v} (hπ : ∀ w ∈ π.1.support, w ∈ S) :
    subsetTransmissionTime p α E S u v ≤ pathWeight p α E π := by
  rw [subsetTransmissionTime_def,
    dite_eq_left ⟨hπ u π.1.start_mem_support, hπ v π.1.end_mem_support⟩]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)

theorem exists_path_subset_pathWeight_eq_subsetTransmissionTime {d m : ℕ} [NeZero m]
    (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ) {S : Finset (DiscreteTorus d m)}
    {u v : DiscreteTorus d m} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ π : (TorusGraph d m).Path u v,
      (∀ w ∈ π.1.support, w ∈ S) ∧ pathWeight p α E π = subsetTransmissionTime p α E S u v := by
  rw [subsetTransmissionTime_def, dite_eq_left ⟨hu, hv⟩]
  obtain ⟨π, hπ_mem, hπ_eq⟩ := Finset.exists_mem_eq_inf' (subsetPathsFinset_nonempty hu hv)
    (pathWeight p α E (u := u) (v := v))
  exact ⟨π, (Finset.mem_filter.mp hπ_mem).2, hπ_eq.symm⟩

theorem subsetTransmissionTime_mono {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    {S₁ S₂ : Finset (DiscreteTorus d m)} {u v : DiscreteTorus d m}
    (hu : u ∈ S₁) (hv : v ∈ S₁) (hS : S₁ ⊆ S₂) :
    subsetTransmissionTime p α E S₂ u v ≤ subsetTransmissionTime p α E S₁ u v := by
  by_cases hm : m = 0
  · simp [subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨π, hπ, hπ_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E hu hv
    rw [← hπ_eq]; exact subsetTransmissionTime_le_pathWeight p α E S₂ fun w hw ↦ hS (hπ w hw)

theorem subsetTransmissionTime_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) :
    0 ≤ subsetTransmissionTime p α E S u v := by
  by_cases hm : m = 0
  · simp [subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩; rw [subsetTransmissionTime_def]; split_ifs
    · exact Finset.le_inf' _ _ fun π _ ↦ pathWeight_nonneg hE π
    · exact le_rfl

@[simp] theorem subsetTransmissionTime_self {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (S : Finset (DiscreteTorus d m)) (u : DiscreteTorus d m) :
    subsetTransmissionTime p α E S u u = 0 := by
  by_cases hm : m = 0
  · simp [subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    by_cases hu : u ∈ S
    · refine le_antisymm ?_ (subsetTransmissionTime_nonneg hE S u u)
      simpa using subsetTransmissionTime_le_pathWeight p α E S (u := u) (v := u)
        (π := SimpleGraph.Path.nil) (by simp [hu])
    · simp [subsetTransmissionTime_def, hu]

theorem subsetTransmissionTime_symm {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) :
    subsetTransmissionTime p α E S u v = subsetTransmissionTime p α E S v u := by
  by_cases hm : m = 0
  · simp [subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    by_cases hS : u ∈ S ∧ v ∈ S
    · refine le_antisymm ?_ ?_
      · obtain ⟨π, hπ, hπ_eq⟩ :=
          exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E hS.2 hS.1
        rw [← hπ_eq, ← pathWeight_reverse]
        exact subsetTransmissionTime_le_pathWeight p α E S (by simpa using hπ)
      · obtain ⟨π, hπ, hπ_eq⟩ :=
          exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E hS.1 hS.2
        rw [← hπ_eq, ← pathWeight_reverse]
        exact subsetTransmissionTime_le_pathWeight p α E S (by simpa using hπ)
    · have hS' : ¬(v ∈ S ∧ u ∈ S) := by tauto
      simp [subsetTransmissionTime_def, hS, hS']

theorem subsetTransmissionTime_triangle {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) {S : Finset (DiscreteTorus d m)} {u v w : DiscreteTorus d m}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    subsetTransmissionTime p α E S u w ≤
      subsetTransmissionTime p α E S u v + subsetTransmissionTime p α E S v w := by
  by_cases hm : m = 0
  · simp [subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨π₁, hπ₁, hπ₁_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E hu hv
    obtain ⟨π₂, hπ₂, hπ₂_eq⟩ := exists_path_subset_pathWeight_eq_subsetTransmissionTime p α E hv hw
    let q : (TorusGraph d m).Walk u w := π₁.1.append π₂.1
    have hq_supp : ∀ x ∈ q.toPath.1.support, x ∈ S := fun x hx ↦ by
      have hx' := SimpleGraph.Walk.support_toPath_subset_support q hx
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx'; exact hx'.elim (hπ₁ x) (hπ₂ x)
    refine (subsetTransmissionTime_le_pathWeight p α E S hq_supp).trans
      ((sublist_map_sum_le (SimpleGraph.Walk.darts_bypass_sublist_darts q) fun _ _ ↦
        edgeWeight_nonneg (hE _)).trans (le_of_eq ?_))
    rw [← hπ₁_eq, ← hπ₂_eq]; simp [pathWeight, q, SimpleGraph.Walk.darts_append]

theorem continuous_subsetTransmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ subsetTransmissionTime p α E S u v) := by
  by_cases hm : m = 0
  · simpa [subsetTransmissionTime, hm] using continuous_const
  · have : NeZero m := ⟨hm⟩
    by_cases hS : u ∈ S ∧ v ∈ S
    · simp_rw [subsetTransmissionTime_def, dite_eq_left hS]
      exact Continuous.finset_inf'_apply (subsetPathsFinset_nonempty hS.1 hS.2)
        fun π _ ↦ continuous_pathWeight p α π
    · simpa [subsetTransmissionTime_def, hS] using continuous_const

theorem measurable_subsetTransmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) (u v : DiscreteTorus d m) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ subsetTransmissionTime p α E S u v) :=
  (continuous_subsetTransmissionTime p α S u v).measurable

/-- First-passage transmission time `X_{u,v} = \min_{π ∈ Π_{u,v}} ∑_{e ∈ π} T_e` between torus
vertices `u` and `v`. -/
noncomputable def transmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) : ℝ :=
  if hm : m = 0 then 0
  else let _ : NeZero m := ⟨hm⟩
    Finset.univ.inf' Finset.univ_nonempty (pathWeight p α E (u := u) (v := v))

theorem transmissionTime_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) : transmissionTime p α E u v =
      Finset.univ.inf' Finset.univ_nonempty (pathWeight p α E (u := u) (v := v)) := by
  simp [transmissionTime, NeZero.ne m]
@[simp] theorem subsetTransmissionTime_univ {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u v : DiscreteTorus d m) :
    subsetTransmissionTime p α E Finset.univ u v = transmissionTime p α E u v := by
  rw [subsetTransmissionTime_def, transmissionTime_def]; simp [subsetPathsFinset]
theorem transmissionTime_le_pathWeight {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) {u v : DiscreteTorus d m} (π : (TorusGraph d m).Path u v) :
    transmissionTime p α E u v ≤ pathWeight p α E π := by
  rw [transmissionTime_def]; exact Finset.inf'_le _ (Finset.mem_univ π)
theorem exists_path_pathWeight_eq_transmissionTime {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u v : DiscreteTorus d m) :
    ∃ π : (TorusGraph d m).Path u v, pathWeight p α E π = transmissionTime p α E u v := by
  rw [transmissionTime_def]
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (pathWeight p α E (u := u) (v := v))
  exact ⟨π, hπ.symm⟩
theorem transmissionTime_le_subsetTransmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) {S : Finset (DiscreteTorus d m)} {u v : DiscreteTorus d m}
    (hu : u ∈ S) (hv : v ∈ S) :
    transmissionTime p α E u v ≤ subsetTransmissionTime p α E S u v := by
  by_cases hm : m = 0
  · simp [transmissionTime, subsetTransmissionTime, hm]
  · have : NeZero m := ⟨hm⟩; rw [← subsetTransmissionTime_univ]
    exact subsetTransmissionTime_mono p α E hu hv (Finset.subset_univ S)
theorem transmissionTime_le_pairWeight {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u v : DiscreteTorus d m) :
    transmissionTime p α E u v ≤ pairWeight p α E u v := by
  by_cases h : u = v
  · subst h; simpa [pairWeight] using
      transmissionTime_le_pathWeight p α E (SimpleGraph.Path.nil : (TorusGraph d m).Path u u)
  · rw [pairWeight_of_ne p α E h]
    simpa using transmissionTime_le_pathWeight p α E (SimpleGraph.Path.singleton (top_adj_of_ne h))
theorem transmissionTime_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (u v : DiscreteTorus d m) : 0 ≤ transmissionTime p α E u v := by
  by_cases hm : m = 0
  · simp [transmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    rw [← subsetTransmissionTime_univ]; exact subsetTransmissionTime_nonneg hE _ u v
@[simp] theorem transmissionTime_self {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (u : DiscreteTorus d m) : transmissionTime p α E u u = 0 := by
  by_cases hm : m = 0
  · simp [transmissionTime, hm]
  · have : NeZero m := ⟨hm⟩; rw [← subsetTransmissionTime_univ, subsetTransmissionTime_self hE]
theorem transmissionTime_symm {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u v : DiscreteTorus d m) : transmissionTime p α E u v = transmissionTime p α E v u := by
  by_cases hm : m = 0
  · simp [transmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    simpa only [subsetTransmissionTime_univ] using subsetTransmissionTime_symm p α E Finset.univ u v
theorem transmissionTime_triangle {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (u v w : DiscreteTorus d m) :
    transmissionTime p α E u w ≤ transmissionTime p α E u v + transmissionTime p α E v w := by
  by_cases hm : m = 0
  · simp [transmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    simpa only [subsetTransmissionTime_univ] using
      subsetTransmissionTime_triangle hE (Finset.mem_univ u) (Finset.mem_univ v) (Finset.mem_univ w)
theorem continuous_transmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (u v : DiscreteTorus d m) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ transmissionTime p α E u v) := by
  by_cases hm : m = 0
  · simpa [transmissionTime, hm] using continuous_const
  · have : NeZero m := ⟨hm⟩
    simpa only [subsetTransmissionTime_univ] using
      continuous_subsetTransmissionTime p α Finset.univ u v
theorem measurable_transmissionTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (u v : DiscreteTorus d m) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ transmissionTime p α E u v) :=
  (continuous_transmissionTime p α u v).measurable

/-- Torus translation `e = {u, v} ↦ {u + w, v + w}` as a permutation of `TorusEdge d m`. -/
def translateEdge {d m : ℕ} (w : DiscreteTorus d m) : TorusEdge d m ≃ TorusEdge d m where
  toFun e := ⟨e.1.map (· + w), by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      simpa using (add_left_injective w).ne (by simpa using he)⟩
  invFun e := ⟨e.1.map (· - w), by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      simpa [sub_eq_add_neg] using (add_left_injective (-w)).ne (by simpa using he)⟩
  left_inv e := by ext; simp [Sym2.map_map]
  right_inv e := by ext; simp [Sym2.map_map]

@[simp] theorem translateEdge_mkTorusEdge {d m : ℕ} (w : DiscreteTorus d m)
    {u v : DiscreteTorus d m} (h : u ≠ v) :
    translateEdge w (mkTorusEdge h) = mkTorusEdge ((add_left_injective w).ne h) := by rfl

@[simp] theorem translateEdge_symm {d m : ℕ} (w : DiscreteTorus d m) :
    (translateEdge w).symm = translateEdge (-w) := by
  ext ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp [translateEdge, sub_eq_add_neg]

@[simp] theorem edgeNorm_translateEdge {d m : ℕ} (p : ℝ≥0∞) (w : DiscreteTorus d m)
    (e : TorusEdge d m) : edgeNorm p (translateEdge w e) = edgeNorm p e := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v =>
    change torusNorm p ((u + w) - (v + w)) = torusNorm p (u - v); rw [add_sub_add_right_eq_sub]

@[simp] theorem edgeWeight_translateEdge {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (w : DiscreteTorus d m) (e : TorusEdge d m) :
    edgeWeight p α (E ∘ translateEdge w) e = edgeWeight p α E (translateEdge w e) := by
  simp [edgeWeight]

private def translateGraphHom {d m : ℕ} (w : DiscreteTorus d m) :
    TorusGraph d m →g TorusGraph d m where
  toFun u := u + w
  map_rel' h := (add_left_injective w).ne h

private theorem walkWeight_map_translateGraphHom {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (w : DiscreteTorus d m) {u v : DiscreteTorus d m}
    (q : (TorusGraph d m).Walk u v) :
    walkWeight p α E (q.map (translateGraphHom w)) = walkWeight p α (E ∘ translateEdge w) q := by
  induction q with
  | nil => simp [walkWeight]
  | @cons a b c hab q ih =>
    unfold walkWeight at ih ⊢
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    rw [ih]; congr 1
    change edgeWeight p α E (mkTorusEdge ((add_left_injective w).ne hab)) =
      edgeWeight p α (E ∘ translateEdge w) (mkTorusEdge hab)
    rw [edgeWeight_translateEdge, translateEdge_mkTorusEdge]

private theorem transmissionTime_le_comp_translateEdge {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (w u v : DiscreteTorus d m) :
    transmissionTime p α E (u + w) (v + w) ≤
      transmissionTime p α (E ∘ translateEdge w) u v := by
  by_cases hm : m = 0
  · simp [transmissionTime, hm]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨π, hπ⟩ := exists_path_pathWeight_eq_transmissionTime p α (E ∘ translateEdge w) u v
    have hwt : pathWeight p α E (π.map (translateGraphHom w) (add_left_injective w)) =
        pathWeight p α (E ∘ translateEdge w) π := walkWeight_map_translateGraphHom p α E w π.1
    rw [← hπ, ← hwt]; exact transmissionTime_le_pathWeight p α E _

theorem transmissionTime_comp_translateEdge {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (w u v : DiscreteTorus d m) :
    transmissionTime p α (E ∘ translateEdge w) u v =
      transmissionTime p α E (u + w) (v + w) := by
  refine le_antisymm ?_ (transmissionTime_le_comp_translateEdge p α E w u v)
  have h := transmissionTime_le_comp_translateEdge p α (E ∘ translateEdge w) (-w) (u + w) (v + w)
  have hcomp : (E ∘ translateEdge w) ∘ translateEdge (-w) = E := by ext; simp [← translateEdge_symm]
  have hu : (u + w) + (-w) = u := by abel
  have hv : (v + w) + (-w) = v := by abel
  rwa [hcomp, hu, hv] at h

/-! ### 3. Scaling Rate Sum `torusRateSum` and Subset Rate Bounds -/

/-- Spatial scaling sum `R_n = ∑_{u ≠ 0} ‖u‖_p^{-α}` on `DiscreteTorus d m` (`0` when `m = 0`). -/
noncomputable def torusRateSum (d m : ℕ) (p : ℝ≥0∞) (α : ℝ) : ℝ :=
  if hm : m = 0 then 0
  else
    let _ : NeZero m := ⟨hm⟩
    ∑ u ∈ Finset.univ.erase (0 : DiscreteTorus d m), torusNorm p u ^ (-α)

theorem torusRateSum_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) :
    torusRateSum d m p α =
      ∑ u ∈ Finset.univ.erase (0 : DiscreteTorus d m), torusNorm p u ^ (-α) := by
  simp [torusRateSum, NeZero.ne m]

theorem torusRateSum_zero_alpha {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    torusRateSum d m p 0 = (m ^ d : ℝ) - 1 := by
  rw [torusRateSum_def]
  have hterm : ∀ u ∈ Finset.univ.erase (0 : DiscreteTorus d m), torusNorm p u ^ (-(0 : ℝ)) = 1 :=
    fun u _ ↦ by rw [torusNorm_eq_minLift hp u, neg_zero, Real.rpow_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_discreteTorus,
    Nat.cast_sub (Nat.one_le_pow d m (NeZero.pos m)), Nat.cast_pow, Nat.cast_one]

theorem torusRateSum_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) : 0 < torusRateSum d m p α := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (DiscreteTorus d m) := nontrivial_discreteTorus hd hm
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : DiscreteTorus d m)
  rw [torusRateSum_def]
  exact Finset.sum_pos' (fun u _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp u) (-α))
    ⟨u₀, Finset.mem_erase.mpr ⟨hu₀, Finset.mem_univ u₀⟩,
     Real.rpow_pos_of_pos (torusNorm_pos_of_ne_zero hp hu₀) (-α)⟩

private def intSupNat {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) : ℕ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ (x i).natAbs
private theorem one_le_intSupNat_of_ne_zero {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℤ} (hx : x ≠ 0) :
    1 ≤ intSupNat hd x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hi)).trans
    (Finset.le_sup' (fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i))
private theorem intSupNat_le_torusNorm_top {d m : ℕ} [NeZero m] (hd : 1 ≤ d)
    (u : DiscreteTorus d m) : (intSupNat hd (torusMinLift u) : ℝ) ≤ torusNorm ⊤ u := by
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    fun j : Fin d ↦ (torusMinLift u j).natAbs
  unfold intSupNat; rw [hi, torusNorm_eq_minLift le_top]
  have hnorm : ((torusMinLift u i).natAbs : ℝ) = ‖((u i).valMinAbs : ℝ)‖ := by
    rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, torusMinLift_apply, Int.cast_natCast]
  rw [hnorm]; exact PiLp.norm_apply_le (WithLp.toLp ⊤ fun j ↦ ((u j).valMinAbs : ℝ)) i

private theorem card_dyadic_shell_le {d : ℕ} (hd : 1 ≤ d) (W' : Finset (Fin d → ℤ)) (j : ℕ) :
    ((W'.filter fun x ↦ Nat.log 2 (intSupNat hd x) = j).card : ℝ) ≤
      (6 : ℝ) ^ d * ((2 : ℝ) ^ j) ^ d := by
  let N : ℕ := 2 ^ (j + 1)
  let B : ℤ := N
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B
  have hsub : W'.filter (fun x ↦ Nat.log 2 (intSupNat hd x) = j) ⊆ box := fun x hx ↦ by
    have hlt : intSupNat hd x < N := by
      dsimp [N]; rw [← (Finset.mem_filter.mp hx).2]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr
      ((Finset.le_sup' (fun k : Fin d ↦ (x k).natAbs) (Finset.mem_univ i)).trans hlt.le)
  have hcard_box : box.card = (2 * N + 1) ^ d := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_fin]
    congr 1; dsimp [B]; omega
  have hle_six : 2 * N + 1 ≤ 6 * 2 ^ j := by
    have := Nat.one_le_pow j 2 (by decide); dsimp [N]; rw [pow_succ]; omega
  have hnat : (W'.filter fun x ↦ Nat.log 2 (intSupNat hd x) = j).card ≤ (6 * 2 ^ j) ^ d :=
    (Finset.card_le_card hsub).trans (hcard_box.le.trans (Nat.pow_le_pow_left hle_six d))
  exact (by exact_mod_cast hnat : _ ≤ (((6 * 2 ^ j) ^ d : ℕ) : ℝ)).trans
    (le_of_eq (by push_cast; rw [mul_pow]))

/-- Uniform subset rate bound: for any finite subset `W ⊆ \mathbb{T}_n^d \setminus \{0\}`,
`∑_{u ∈ W} ‖u‖_p^{-α} ≤ C |W|^{1 - α/d}` with `C > 0` depending only on `(d, α)`. -/
theorem exists_subset_rate_sum_bound {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (W : Finset (DiscreteTorus d m)),
      0 ∉ W → ∑ u ∈ W, torusNorm p u ^ (-α) ≤ C * (W.card : ℝ) ^ (1 - α / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub_pos : 0 < (d : ℝ) - α := sub_pos.mpr hαd
  have hexp_pos : 0 < 1 - α / (d : ℝ) := sub_pos.mpr ((div_lt_one hd_pos).mpr hαd)
  let q : ℝ := (2 : ℝ) ^ ((d : ℝ) - α)
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hsub_pos
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt
  let C : ℝ := 1 + (6 : ℝ) ^ d * (q / (q - 1))
  refine ⟨C, by positivity, fun m _ W h0W ↦ ?_⟩
  by_cases hW : W.card = 0
  · rw [Finset.card_eq_zero.mp hW, Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow hexp_pos.ne', mul_zero]
  have hW_pos : 1 ≤ W.card := Nat.one_le_iff_ne_zero.mpr hW
  let emb : DiscreteTorus d m ↪ (Fin d → ℤ) := ⟨torusMinLift, torusMinLift_injective⟩
  let W' : Finset (Fin d → ℤ) := W.map emb
  have h0W' : (0 : Fin d → ℤ) ∉ W' := fun hmem ↦ by
    rcases Finset.mem_map.mp hmem with ⟨u, huW, hu0⟩
    have hu_zero : u = (0 : DiscreteTorus d m) :=
      torusMinLift_injective (by ext i; simpa [emb] using congr_fun hu0 i)
    exact h0W (hu_zero ▸ huW)
  have hsum_le : ∑ u ∈ W, torusNorm p u ^ (-α) ≤ ∑ x ∈ W', (intSupNat hd x : ℝ) ^ (-α) := by
    rw [Finset.sum_map]; refine Finset.sum_le_sum fun u huW ↦ ?_
    have hxu0 : emb u ≠ 0 := fun h ↦ h0W' (h ▸ Finset.mem_map_of_mem emb huW)
    have hr1 : (1 : ℝ) ≤ intSupNat hd (emb u) :=
      by exact_mod_cast one_le_intSupNat_of_ne_zero hd hxu0
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr1)
      ((intSupNat_le_torusNorm_top hd u).trans (torusNorm_top_le hp u)) (neg_nonpos.mpr hα₀)
  let R : ℝ := (W.card : ℝ) ^ (1 / (d : ℝ))
  have hR_ge_one : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hW_pos) (by positivity)
  let K : ℕ := Nat.floor R
  have hK_pos : 1 ≤ K := (Nat.one_le_floor_iff R).mpr hR_ge_one
  let W₁ : Finset (Fin d → ℤ) := W'.filter fun x ↦ intSupNat hd x ≤ K
  let W₂ : Finset (Fin d → ℤ) := W'.filter fun x ↦ ¬intSupNat hd x ≤ K
  have hW₂_le : ∑ x ∈ W₂, (intSupNat hd x : ℝ) ^ (-α) ≤ (W.card : ℝ) ^ (1 - α / (d : ℝ)) := by
    have hterm : ∀ x ∈ W₂, (intSupNat hd x : ℝ) ^ (-α) ≤ R ^ (-α) := fun x hx ↦ by
      have hgt : K + 1 ≤ intSupNat hd x := by have := (Finset.mem_filter.mp hx).2; omega
      have hR_lt : R < (K : ℝ) + 1 := by simpa [K] using Nat.lt_floor_add_one R
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR_ge_one)
        (hR_lt.le.trans (by exact_mod_cast hgt)) (neg_nonpos.mpr hα₀)
    have hcard_le : (W₂.card : ℝ) ≤ W.card := by
      rw [← Finset.card_map emb]; exact_mod_cast Finset.card_filter_le W' _
    have hcard_pos : (0 : ℝ) < W.card := by exact_mod_cast hW_pos
    have hexp_eq : 1 + 1 / (d : ℝ) * -α = 1 - α / (d : ℝ) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard_le
      (Real.rpow_nonneg (zero_le_one.trans hR_ge_one) _)).trans (le_of_eq ?_)
    dsimp [R]; rw [← Real.rpow_mul hcard_pos.le, ← Real.rpow_one_add' hcard_pos.le]
    · rw [hexp_eq]
    · linarith [hexp_pos, hexp_eq]
  let L : ℕ := Nat.log 2 K
  have hmaps : ∀ x ∈ W₁, Nat.log 2 (intSupNat hd x) ∈ Finset.range (L + 1) := fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.log_mono_right (Finset.mem_filter.mp hx).2))
  have hW₁_le : ∑ x ∈ W₁, (intSupNat hd x : ℝ) ^ (-α) ≤
      (6 : ℝ) ^ d * (q / (q - 1)) * (W.card : ℝ) ^ (1 - α / (d : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell : ∀ j ∈ Finset.range (L + 1),
        ∑ x ∈ W₁.filter (fun x ↦ Nat.log 2 (intSupNat hd x) = j), (intSupNat hd x : ℝ) ^ (-α) ≤
          (6 : ℝ) ^ d * q ^ j := fun j _ ↦ by
      have hterm : ∀ x ∈ W₁.filter (fun x ↦ Nat.log 2 (intSupNat hd x) = j),
          (intSupNat hd x : ℝ) ^ (-α) ≤ ((2 : ℝ) ^ j) ^ (-α) := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxW₁, hlog⟩
        have hx0 : x ≠ 0 := fun h ↦ h0W' (h ▸ (Finset.mem_filter.mp hxW₁).1)
        have hr_ne := (Nat.zero_lt_of_lt (one_le_intSupNat_of_ne_zero hd hx0)).ne'
        have hpow_le : 2 ^ j ≤ intSupNat hd x := by rw [← hlog]; exact Nat.pow_log_le_self 2 hr_ne
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hpow_le)
          (neg_nonpos.mpr hα₀)
      have hsub_filter : (W₁.filter (fun x ↦ Nat.log 2 (intSupNat hd x) = j)).card ≤
          (W'.filter (fun x ↦ Nat.log 2 (intSupNat hd x) = j)).card :=
        Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
      have hcard := (Nat.cast_le.mpr hsub_filter).trans (card_dyadic_shell_le hd W' j)
      refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
      rw [mul_assoc]; congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ j) d, ← Real.rpow_add (by positivity),
        ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two]
      dsimp [q]; rw [← Real.rpow_natCast _ j, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hgeom : ∑ j ∈ Finset.range (L + 1), q ^ j ≤ (q / (q - 1)) * q ^ L := by
      rw [geom_sum_eq hq_gt.ne', pow_succ', div_le_iff₀ hq_sub_pos, div_mul_eq_mul_div,
        div_mul_cancel₀ _ hq_sub_pos.ne']; linarith
    have hqL : q ^ L ≤ (W.card : ℝ) ^ (1 - α / (d : ℝ)) := by
      have h2L_le_R : ((2 : ℝ) ^ L) ≤ R :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : K ≠ 0) : ((2 : ℝ) ^ L) ≤ K).trans
          (Nat.floor_le (zero_le_one.trans hR_ge_one))
      have hqL_eq : q ^ L = ((2 : ℝ) ^ L) ^ ((d : ℝ) - α) := by
        dsimp [q]; rw [← Real.rpow_natCast _ L, ← Real.rpow_natCast 2 L,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
      rw [hqL_eq]
      refine (Real.rpow_le_rpow (by positivity) h2L_le_R hsub_pos.le).trans (le_of_eq ?_)
      have hcard_pos : (0 : ℝ) < W.card := by exact_mod_cast hW_pos
      dsimp [R]; rw [← Real.rpow_mul hcard_pos.le]; congr 1; field_simp
    refine (Finset.sum_le_sum hshell).trans ?_; rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hgeom.trans
      (mul_le_mul_of_nonneg_left hqL (by positivity))) (by positivity)).trans (le_of_eq ?_); ring
  refine hsum_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not W' (fun x ↦ intSupNat hd x ≤ K)]
  exact (add_le_add hW₁_le hW₂_le).trans (le_of_eq (by dsimp [C]; ring))

/-- Two-sided scaling order bounds `c_{lo} m^{d - α} ≤ R_n ≤ c_{hi} m^{d - α}` for all `m ≥ 2`. -/
theorem exists_torusRateSum_bounds {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ ∀ m : ℕ, 2 ≤ m →
      c_lo * (m : ℝ) ^ ((d : ℝ) - α) ≤ torusRateSum d m p α ∧
        torusRateSum d m p α ≤ c_hi * (m : ℝ) ^ ((d : ℝ) - α) := by
  obtain ⟨c_hi, hc_hi_pos, h_upper⟩ := exists_subset_rate_sum_bound hd hp hα₀ hαd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let c_lo : ℝ := (1 / (2 : ℝ) ^ (d + 1)) * (d : ℝ) ^ (-α)
  refine ⟨c_lo, c_hi, by positivity, hc_hi_pos, fun m hm ↦ ⟨?_, ?_⟩⟩
  · have : NeZero m := ⟨by omega⟩
    let boxEmb : (Fin d → Fin (m / 2 + 1)) ↪ DiscreteTorus d m :=
      ⟨fun f i ↦ ((f i : ℕ) : ZMod m), fun f g hfg ↦ by
        ext i
        have hlt_f : (f i : ℕ) < m := by have := (f i).isLt; omega
        have hlt_g : (g i : ℕ) < m := by have := (g i).isLt; omega
        simpa [ZMod.val_natCast_of_lt hlt_f, ZMod.val_natCast_of_lt hlt_g] using
          congr_arg ZMod.val (congr_fun hfg i)⟩
    let B : Finset (DiscreteTorus d m) := (Finset.univ.map boxEmb).erase (0 : DiscreteTorus d m)
    have h0_mem : (0 : DiscreteTorus d m) ∈ Finset.univ.map boxEmb :=
      Finset.mem_map.mpr ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _, by
        ext i; change ((0 : ℕ) : ZMod m) = 0; simp⟩
    have hB_card : B.card = (m / 2 + 1) ^ d - 1 := by simp [B, Finset.card_erase_of_mem h0_mem]
    have hB_sub : B ⊆ Finset.univ.erase (0 : DiscreteTorus d m) :=
      Finset.erase_subset_erase _ (Finset.subset_univ _)
    have hpow_ge_two : 2 ≤ (m / 2 + 1) ^ d :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (Nat.pow_le_pow_left (by omega) d)
    have hcard_half : ((((m / 2 : ℕ) : ℝ) + 1) ^ d) / 2 ≤ (B.card : ℝ) := by
      rw [hB_card, Nat.cast_sub (by omega : 1 ≤ (m / 2 + 1) ^ d), Nat.cast_pow, Nat.cast_add,
        Nat.cast_one]
      have hcast : (2 : ℝ) ≤ (((m / 2 : ℕ) : ℝ) + 1) ^ d := by exact_mod_cast hpow_ge_two
      linarith
    have hm_half : (m : ℝ) / 2 ≤ ((m / 2 : ℕ) : ℝ) + 1 := by
      have hcast : (m : ℝ) ≤ 2 * (((m / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast (show m ≤ _ by omega)
      linarith
    have hB_lower : (1 / (2 : ℝ) ^ (d + 1)) * (m : ℝ) ^ (d : ℝ) ≤ (B.card : ℝ) := by
      have heq : (1 / (2 : ℝ) ^ (d + 1)) * (m : ℝ) ^ (d : ℝ) = (((m : ℝ) / 2) ^ d) / 2 := by
        rw [Real.rpow_natCast, div_pow, pow_succ]; ring
      rw [heq]; exact (by gcongr : (((m : ℝ) / 2) ^ d) / 2 ≤ _).trans hcard_half
    have hterm_lower : ∀ u ∈ B, ((d : ℝ) * (m : ℝ)) ^ (-α) ≤ torusNorm p u ^ (-α) := fun u hu ↦
      Real.rpow_le_rpow_of_nonpos (torusNorm_pos_of_ne_zero hp (Finset.mem_erase.mp hu).1)
        (torusNorm_le_dim_mul_side hp hd u) (neg_nonpos.mpr hα₀)
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [torusRateSum_def]
    have hprod : c_lo * (m : ℝ) ^ ((d : ℝ) - α) =
        ((1 / (2 : ℝ) ^ (d + 1)) * (m : ℝ) ^ (d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ (-α) := by
      dsimp [c_lo]; rw [Real.mul_rpow hd_pos.le hm_pos.le, sub_eq_add_neg, Real.rpow_add hm_pos]
      ring
    rw [hprod]; refine (mul_le_mul_of_nonneg_right hB_lower (by positivity)).trans ?_
    have hconst : (B.card : ℝ) * ((d : ℝ) * (m : ℝ)) ^ (-α) =
        ∑ _u ∈ B, ((d : ℝ) * (m : ℝ)) ^ (-α) := by simp
    rw [hconst]; exact (Finset.sum_le_sum hterm_lower).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun u _ _ ↦
        Real.rpow_nonneg (torusNorm_nonneg hp u) (-α))
  · have : NeZero m := ⟨by omega⟩
    let W : Finset (DiscreteTorus d m) := Finset.univ.erase 0
    have hW_card : (W.card : ℝ) ≤ (m : ℝ) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (card_discreteTorus d m ▸ Finset.card_le_univ W : W.card ≤ m ^ d)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hexp_nonneg : 0 ≤ 1 - α / (d : ℝ) := sub_nonneg.mpr ((div_lt_one hd_pos).mpr hαd).le
    rw [torusRateSum_def]
    refine (h_upper m W (Finset.notMem_erase 0 Finset.univ)).trans ?_
    refine (by gcongr : _ ≤ c_hi * ((m : ℝ) ^ (d : ℝ)) ^ (1 - α / (d : ℝ))).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hm_pos.le]; congr 2; field_simp

/-! ### 4. Balls, Discovery Times, Flooding Time, Diameter, and Canonical Probability Space -/

/-- Closed first-passage percolation ball `B_v(t) = \{u ∈ \mathbb{T}_n^d : X_{v,u} ≤ t\}`. -/
noncomputable def fppBall {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) (t : ℝ) : Finset (DiscreteTorus d m) :=
  if hm : m = 0 then ∅
  else
    let _ : NeZero m := ⟨hm⟩
    let _ := Classical.propDecidable
    Finset.univ.filter fun u ↦ transmissionTime p α E v u ≤ t

@[simp, grind =] theorem mem_fppBall {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} {v u : DiscreteTorus d m} {t : ℝ} :
    u ∈ fppBall p α E v t ↔ transmissionTime p α E v u ≤ t := by
  classical simp [fppBall, NeZero.ne m]

theorem fppBall_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) (t : ℝ)
    [DecidablePred fun u : DiscreteTorus d m ↦ transmissionTime p α E v u ≤ t] :
    fppBall p α E v t = Finset.univ.filter fun u ↦ transmissionTime p α E v u ≤ t := by ext; simp

theorem self_mem_fppBall {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m) {t : ℝ} (ht : 0 ≤ t) :
    v ∈ fppBall p α E v t := by simpa [transmissionTime_self hE] using ht

theorem fppBall_mono {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    {v : DiscreteTorus d m} {s t : ℝ} (hst : s ≤ t) : fppBall p α E v s ⊆ fppBall p α E v t := by
  by_cases hm : m = 0
  · simp [fppBall, hm]
  · have : NeZero m := ⟨hm⟩; exact fun _ hu ↦ mem_fppBall.mpr ((mem_fppBall.mp hu).trans hst)

theorem card_fppBall_translateEdge {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (w v : DiscreteTorus d m) (t : ℝ) :
    (fppBall p α (E ∘ translateEdge w) v t).card = (fppBall p α E (v + w) t).card := by
  by_cases hm : m = 0
  · simp [fppBall, hm]
  · have : NeZero m := ⟨hm⟩
    refine Finset.card_bij (fun u _ ↦ u + w) ?_ (fun _ _ _ _ h ↦ add_left_injective w h) ?_
    · intro u hu; rw [mem_fppBall] at hu ⊢; rwa [← transmissionTime_comp_translateEdge]
    · intro u hu; refine ⟨u - w, ?_, by abel⟩
      rw [mem_fppBall] at hu ⊢; simpa [transmissionTime_comp_translateEdge, sub_add_cancel] using hu

/-- Flooding time `\max_{u ∈ \mathbb{T}_n^d} X_{v,u}` from a source vertex `v`. -/
noncomputable def floodingTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) : ℝ :=
  if hm : m = 0 then 0
  else let _ : NeZero m := ⟨hm⟩
    Finset.univ.sup' Finset.univ_nonempty fun u ↦ transmissionTime p α E v u

theorem floodingTime_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) : floodingTime p α E v =
      Finset.univ.sup' Finset.univ_nonempty fun u ↦ transmissionTime p α E v u := by
  simp [floodingTime, NeZero.ne m]
theorem transmissionTime_le_floodingTime {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v u : DiscreteTorus d m) :
    transmissionTime p α E v u ≤ floodingTime p α E v := by
  rw [floodingTime_def]
  exact Finset.le_sup' (fun w ↦ transmissionTime p α E v w) (Finset.mem_univ u)
theorem floodingTime_le_iff {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (t : ℝ) :
    floodingTime p α E v ≤ t ↔ ∀ u, transmissionTime p α E v u ≤ t := by
  rw [floodingTime_def, Finset.sup'_le_iff]; simp
theorem floodingTime_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m) : 0 ≤ floodingTime p α E v := by
  by_cases hm : m = 0
  · simp [floodingTime, hm]
  · have : NeZero m := ⟨hm⟩
    exact (transmissionTime_nonneg hE v v).trans (transmissionTime_le_floodingTime p α E v v)
theorem continuous_floodingTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (v : DiscreteTorus d m) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ floodingTime p α E v) := by
  by_cases hm : m = 0
  · simpa [floodingTime, hm] using continuous_const
  · have : NeZero m := ⟨hm⟩; simp_rw [floodingTime_def]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ ↦
      continuous_transmissionTime p α v u
theorem measurable_floodingTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (v : DiscreteTorus d m) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ floodingTime p α E v) :=
  (continuous_floodingTime p α v).measurable

/-- First-passage percolation diameter `\max_{u, v ∈ \mathbb{T}_n^d} X_{u,v}`. -/
noncomputable def fppDiameter {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ) : ℝ :=
  if hm : m = 0 then 0
  else let _ : NeZero m := ⟨hm⟩
    Finset.univ.sup' Finset.univ_nonempty
      fun uv : DiscreteTorus d m × DiscreteTorus d m ↦ transmissionTime p α E uv.1 uv.2

theorem fppDiameter_def {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ) :
    fppDiameter p α E = Finset.univ.sup' Finset.univ_nonempty
      fun uv : DiscreteTorus d m × DiscreteTorus d m ↦ transmissionTime p α E uv.1 uv.2 := by
  simp [fppDiameter, NeZero.ne m]
theorem transmissionTime_le_fppDiameter {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u v : DiscreteTorus d m) :
    transmissionTime p α E u v ≤ fppDiameter p α E := by
  rw [fppDiameter_def]
  exact Finset.le_sup'
    (fun uv : DiscreteTorus d m × DiscreteTorus d m ↦ transmissionTime p α E uv.1 uv.2)
    (Finset.mem_univ (u, v))
theorem floodingTime_le_fppDiameter {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) :
    floodingTime p α E v ≤ fppDiameter p α E := by
  by_cases hm : m = 0
  · simp [floodingTime, fppDiameter, hm]
  · have : NeZero m := ⟨hm⟩
    exact (floodingTime_le_iff p α E v _).mpr fun u ↦ transmissionTime_le_fppDiameter p α E v u
theorem fppDiameter_le_iff {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (t : ℝ) :
    fppDiameter p α E ≤ t ↔ ∀ u v, transmissionTime p α E u v ≤ t := by
  rw [fppDiameter_def, Finset.sup'_le_iff]; simp [Prod.forall]
theorem fppDiameter_nonneg {d m : ℕ} {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) : 0 ≤ fppDiameter p α E := by
  by_cases hm : m = 0
  · simp [fppDiameter, hm]
  · have : NeZero m := ⟨hm⟩
    exact (transmissionTime_nonneg hE 0 0).trans (transmissionTime_le_fppDiameter p α E 0 0)
theorem continuous_fppDiameter {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ fppDiameter p α E) := by
  by_cases hm : m = 0
  · simpa [fppDiameter, hm] using continuous_const
  · have : NeZero m := ⟨hm⟩; simp_rw [fppDiameter_def]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun uv _ ↦
      continuous_transmissionTime p α uv.1 uv.2
theorem measurable_fppDiameter {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ fppDiameter p α E) :=
  (continuous_fppDiameter p α).measurable

/-- Discovery time `τ_k = \inf \{t ≥ 0 : |B_v(t)| ≥ k + 1\}` of the `k`-th vertex from `v`. -/
noncomputable def discoveryTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) (k : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card}

theorem discoveryTime_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) (k : ℕ) :
    discoveryTime p α E v k = sInf {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} := by rfl
private theorem discoverySet_bddBelow {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (k : ℕ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} := ⟨0, fun _ ht ↦ ht.1⟩
private theorem powersetCard_torus_nonempty {d m k : ℕ} [NeZero m] (hk : k < m ^ d) :
    ((Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1)).Nonempty := by
  rw [Finset.powersetCard_nonempty, Finset.card_univ, card_discreteTorus]; omega

theorem exists_subset_card_eq_iff_card_fppBall {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} {v : DiscreteTorus d m} {t : ℝ} {r : ℕ} :
    r ≤ (fppBall p α E v t).card ↔
      ∃ S : Finset (DiscreteTorus d m), S.card = r ∧ ∀ u ∈ S, transmissionTime p α E v u ≤ t :=
  ⟨fun hr ↦ let ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hr
    ⟨S, hcard, fun _ hu ↦ mem_fppBall.mp (hsub hu)⟩,
   fun ⟨_, hcard, hS⟩ ↦ hcard ▸ Finset.card_le_card fun u hu ↦ mem_fppBall.mpr (hS u hu)⟩

private theorem discoveryTime_eq_inf'_powersetCard {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) {k : ℕ} (hk : k < m ^ d) :
    discoveryTime p α E v k =
      ((Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1)).inf'
        (powersetCard_torus_nonempty hk) fun S ↦
          if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (transmissionTime p α E v u) else 0 := by
  let F := (Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1)
  have hF_ne : F.Nonempty := powersetCard_torus_nonempty hk
  have hS_ne : ∀ S ∈ F, S.Nonempty := fun S hS ↦ by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
  let rhs := F.inf' hF_ne fun S ↦
    if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (transmissionTime p α E v u) else 0
  have hrhs_nonneg : 0 ≤ rhs := by
    rw [Finset.le_inf'_iff]; intro S hS; rw [dite_eq_left (hS_ne S hS)]
    obtain ⟨u, hu⟩ := hS_ne S hS
    exact (le_max_left 0 _).trans
      (Finset.le_sup' (fun w ↦ max 0 (transmissionTime p α E v w)) hu)
  have hrhs_mem : rhs ∈ {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} := by
    obtain ⟨S, hSF, hS_eq⟩ := Finset.exists_mem_eq_inf' hF_ne fun S ↦
      if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (transmissionTime p α E v u) else 0
    refine ⟨hrhs_nonneg, exists_subset_card_eq_iff_card_fppBall.mpr
      ⟨S, (Finset.mem_powersetCard.mp hSF).2, fun u hu ↦ ?_⟩⟩
    have hle : max 0 (transmissionTime p α E v u) ≤ rhs := by
      change _ ≤ F.inf' hF_ne _; rw [hS_eq, dite_eq_left (hS_ne S hSF)]
      exact Finset.le_sup' (fun w ↦ max 0 (transmissionTime p α E v w)) hu
    exact (le_max_right 0 _).trans hle
  exact le_antisymm (csInf_le (discoverySet_bddBelow p α E v k) hrhs_mem)
    (le_csInf ⟨rhs, hrhs_mem⟩ fun t ⟨ht0, htk⟩ ↦ by
      obtain ⟨S, hS_card, hS_le⟩ := exists_subset_card_eq_iff_card_fppBall.mp htk
      have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
      refine (Finset.inf'_le _ hSF).trans ?_
      rw [dite_eq_left (hS_ne S hSF), Finset.sup'_le_iff]
      exact fun u hu ↦ max_le ht0 (hS_le u hu))

theorem discoveryTime_nonneg {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (v : DiscreteTorus d m) (k : ℕ) : 0 ≤ discoveryTime p α E v k := by
  rw [discoveryTime_def]
  rcases Set.eq_empty_or_nonempty {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} with he | hne
  · rw [he, Real.sInf_empty]
  · exact le_csInf hne fun _ ht ↦ ht.1
@[simp] theorem discoveryTime_zero {d m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m) :
    discoveryTime p α E v 0 = 0 := by
  have : NeZero m := ⟨by omega⟩
  refine le_antisymm ?_ (discoveryTime_nonneg p α E v 0); rw [discoveryTime_def]
  exact csInf_le (discoverySet_bddBelow p α E v 0)
    ⟨le_rfl, Finset.one_le_card.mpr ⟨v, self_mem_fppBall hE v le_rfl⟩⟩

theorem card_fppBall_discoveryTime_ge {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m)
    {k : ℕ} (hk : k < m ^ d) :
    k + 1 ≤ (fppBall p α E v (discoveryTime p α E v k)).card := by
  let F := (Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1)
  have hS_ne : ∀ S ∈ F, S.Nonempty := fun S hS ↦ by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
  obtain ⟨S, hSF, hS_eq⟩ := Finset.exists_mem_eq_inf' (powersetCard_torus_nonempty hk) fun S ↦
    if hS : S.Nonempty then S.sup' hS fun u ↦ max 0 (transmissionTime p α E v u) else 0
  refine exists_subset_card_eq_iff_card_fppBall.mpr
    ⟨S, (Finset.mem_powersetCard.mp hSF).2, fun u hu ↦ ?_⟩
  have h0 : max 0 (transmissionTime p α E v u) = transmissionTime p α E v u :=
    max_eq_right (transmissionTime_nonneg hE v u)
  rw [discoveryTime_eq_inf'_powersetCard p α E v hk, ← h0]
  change _ ≤ F.inf' _ _; rw [hS_eq, dite_eq_left (hS_ne S hSF)]
  exact Finset.le_sup' (fun w ↦ max 0 (transmissionTime p α E v w)) hu

theorem discoveryTime_le_iff_card_fppBall {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m)
    {k : ℕ} (hk : k < m ^ d) {t : ℝ} (ht : 0 ≤ t) :
    discoveryTime p α E v k ≤ t ↔ k + 1 ≤ (fppBall p α E v t).card :=
  ⟨fun hle ↦ (card_fppBall_discoveryTime_ge hE v hk).trans
    (Finset.card_le_card (fppBall_mono hle)),
   fun hcard ↦ csInf_le (discoverySet_bddBelow p α E v k) ⟨ht, hcard⟩⟩
theorem discoveryTime_mono {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (v : DiscreteTorus d m)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < m ^ d) :
    discoveryTime p α E v j ≤ discoveryTime p α E v k :=
  (discoveryTime_le_iff_card_fppBall hE v (hjk.trans_lt hk)
    (discoveryTime_nonneg p α E v k)).mpr
    ((Nat.add_le_add_right hjk 1).trans (card_fppBall_discoveryTime_ge hE v hk))

theorem continuous_discoveryTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (v : DiscreteTorus d m) (k : ℕ) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ discoveryTime p α E v k) := by
  by_cases hm : m = 0
  · have hconst : (fun E : TorusEdge d m → ℝ ↦ discoveryTime p α E v k) = fun _ ↦ 0 := by
      ext E
      have hempty : {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} = ∅ := by
        ext t; simp [fppBall, hm]
      rw [discoveryTime_def, hempty, Real.sInf_empty]
    rw [hconst]; exact continuous_const
  · have : NeZero m := ⟨hm⟩
    by_cases hk : k < m ^ d
    · have hS_ne : ∀ S ∈ (Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1),
          S.Nonempty := fun S hS ↦ by
        rw [← Finset.card_pos, (Finset.mem_powersetCard.mp hS).2]; omega
      simp_rw [discoveryTime_eq_inf'_powersetCard p α _ v hk]
      refine Continuous.finset_inf'_apply (powersetCard_torus_nonempty hk) fun S hSF ↦ ?_
      simp_rw [dite_eq_left (hS_ne S hSF)]
      exact Continuous.finset_sup'_apply (hS_ne S hSF) fun u _ ↦
        continuous_const.max (continuous_transmissionTime p α v u)
    · have hconst : (fun E : TorusEdge d m → ℝ ↦ discoveryTime p α E v k) = fun _ ↦ 0 := by
        ext E
        have hempty : {t : ℝ | 0 ≤ t ∧ k + 1 ≤ (fppBall p α E v t).card} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro _
          have hle : (fppBall p α E v t).card ≤ m ^ d :=
            card_discreteTorus d m ▸ Finset.card_le_univ _
          omega
        rw [discoveryTime_def, hempty, Real.sInf_empty]
      rw [hconst]; exact continuous_const
theorem measurable_discoveryTime {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (v : DiscreteTorus d m) (k : ℕ) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ discoveryTime p α E v k) :=
  (continuous_discoveryTime p α v k).measurable

theorem card_fppBall_eq_of_injective_discoveryTime {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {v : DiscreteTorus d m}
    (hinj : Function.Injective (transmissionTime p α E v)) {k : ℕ} (hk : k < m ^ d) :
    (fppBall p α E v (discoveryTime p α E v k)).card = k + 1 := by
  classical
  refine le_antisymm ?_ (card_fppBall_discoveryTime_ge (p := p) (α := α) hE v hk)
  by_contra! hgt
  obtain ⟨T, hT_card, hT_le⟩ := exists_subset_card_eq_iff_card_fppBall.mp hgt
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀T, hu₀_max⟩ := T.exists_mem_eq_sup' hT_ne (transmissionTime p α E v)
  let S := T.erase u₀
  have hS_card : S.card = k + 1 := by rw [Finset.card_erase_of_mem hu₀T, hT_card]; omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨w, hwS⟩ := hS_ne
  have hw_lt_u₀ : transmissionTime p α E v w < transmissionTime p α E v u₀ :=
    lt_of_le_of_ne (hu₀_max ▸ Finset.le_sup' (transmissionTime p α E v)
      (Finset.mem_of_mem_erase hwS)) (hinj.ne (Finset.mem_erase.mp hwS).1)
  have hτ_pos : 0 < discoveryTime p α E v k :=
    (lt_of_le_of_lt (transmissionTime_nonneg hE v w) hw_lt_u₀).trans_le (hT_le u₀ hu₀T)
  have hSF : S ∈ (Finset.univ : Finset (DiscreteTorus d m)).powersetCard (k + 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
  have hlt_self : discoveryTime p α E v k < discoveryTime p α E v k := by
    conv_lhs => rw [discoveryTime_eq_inf'_powersetCard p α E v hk]
    refine (Finset.inf'_le _ hSF).trans_lt ?_
    rw [dite_eq_left hS_ne, Finset.sup'_lt_iff]; intro u huS
    refine max_lt hτ_pos (lt_of_lt_of_le ?_ (hT_le u₀ hu₀T))
    exact lt_of_le_of_ne (hu₀_max ▸ Finset.le_sup' (transmissionTime p α E v)
      (Finset.mem_of_mem_erase huS)) (hinj.ne (Finset.mem_erase.mp huS).1)
  exact hlt_self.false

/-- Under distinct transmission times from `v`, `discoveryTime` satisfies the source paper's
recursive formula `τ_k = \inf \{t > τ_{k-1} : |B_v(t)| = k + 1\}` for `1 ≤ k < m ^ d`. -/
theorem discoveryTime_eq_sInf_gt_of_injective {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) {v : DiscreteTorus d m}
    (hinj : Function.Injective (transmissionTime p α E v))
    {k : ℕ} (hk_pos : 1 ≤ k) (hk : k < m ^ d) :
    discoveryTime p α E v k =
      sInf {t : ℝ | discoveryTime p α E v (k - 1) < t ∧ (fppBall p α E v t).card = k + 1} := by
  have hcard_prev : (fppBall p α E v (discoveryTime p α E v (k - 1))).card = k := by
    have h := card_fppBall_eq_of_injective_discoveryTime hE hinj (by omega : k - 1 < m ^ d)
    rwa [Nat.sub_add_cancel hk_pos] at h
  have hcard_cur := card_fppBall_eq_of_injective_discoveryTime hE hinj hk
  have hlt : discoveryTime p α E v (k - 1) < discoveryTime p α E v k :=
    lt_of_le_of_ne (discoveryTime_mono hE v (Nat.sub_le k 1) hk) fun heq ↦ by
      have hbad : k = k + 1 := hcard_prev.symm.trans ((congrArg (fun t ↦
        (fppBall p α E v t).card) heq).trans hcard_cur)
      omega
  have hmem : discoveryTime p α E v k ∈
      {t : ℝ | discoveryTime p α E v (k - 1) < t ∧ (fppBall p α E v t).card = k + 1} :=
    ⟨hlt, hcard_cur⟩
  exact le_antisymm
    (le_csInf ⟨_, hmem⟩ fun t ⟨ht_gt, ht_card⟩ ↦ csInf_le (discoverySet_bddBelow p α E v k)
      ⟨(discoveryTime_nonneg p α E v (k - 1)).trans ht_gt.le, ht_card.symm.le⟩)
    (csInf_le ⟨_, fun _ ht ↦ ht.1.le⟩ hmem)

/-- Predicate stating that `E : TorusEdge d m → Ω → ℝ` is a family of i.i.d. rate-one exponential
random variables under `P`. -/
def IsIidRateOneExp {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : TorusEdge d m → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun E P ∧
    ∀ e, ProbabilityTheory.HasLaw (E e) (ProbabilityTheory.expMeasure 1) P
theorem isIidRateOneExp_iff {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : TorusEdge d m → Ω → ℝ) : IsIidRateOneExp P E ↔
      ProbabilityTheory.iIndepFun E P ∧
        ∀ e, ProbabilityTheory.HasLaw (E e) (ProbabilityTheory.expMeasure 1) P := by rfl
theorem IsIidRateOneExp.aemeasurable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) (e : TorusEdge d m) :
    AEMeasurable (E e) P := (hE.2 e).aemeasurable
private theorem expMeasure_one_Iic_zero : ProbabilityTheory.expMeasure 1 (Set.Iic (0 : ℝ)) = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) 0 = 0 := by
    simp [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcdf
  exact hcdf.resolve_right (measure_ne_top _ _)
theorem IsIidRateOneExp.ae_pos {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) :
    ∀ᵐ ω ∂P, ∀ e : TorusEdge d m, 0 < E e ω := by
  rw [ae_all_iff]; intro e
  have hm : Measurable (fun x : ℝ ↦ 0 < x) :=
    measurableSet_setOfPred.mp (measurableSet_Ioi (a := (0 : ℝ)))
  rw [(hE.2 e).ae_iff hm, ae_iff]
  have hset : {a : ℝ | ¬0 < a} = Set.Iic (0 : ℝ) := by ext a; simp
  rw [hset]; exact expMeasure_one_Iic_zero
theorem IsIidRateOneExp.ae_nonneg {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E) :
    ∀ᵐ ω ∂P, ∀ e : TorusEdge d m, 0 ≤ E e ω :=
  hE.ae_pos.mono fun _ hω e ↦ (hω e).le

/-- Predicate stating that `(U, V)` is uniformly distributed over ordered pairs of distinct torus
vertices under `P`. -/
def IsUniformDistinctPair {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → DiscreteTorus d m) : Prop :=
  Measurable U ∧ Measurable V ∧ (∀ᵐ ω ∂P, U ω ≠ V ω) ∧
    ∀ u v : DiscreteTorus d m, u ≠ v →
      P.real {ω | U ω = u ∧ V ω = v} = 1 / ((m ^ d : ℝ) * ((m ^ d : ℝ) - 1))
theorem isUniformDistinctPair_iff {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → DiscreteTorus d m) : IsUniformDistinctPair P U V ↔
      Measurable U ∧ Measurable V ∧ (∀ᵐ ω ∂P, U ω ≠ V ω) ∧
        ∀ u v : DiscreteTorus d m, u ≠ v →
          P.real {ω | U ω = u ∧ V ω = v} = 1 / ((m ^ d : ℝ) * ((m ^ d : ℝ) - 1)) := by rfl

/-- Set of ordered pairs of distinct vertices in `DiscreteTorus d m`. -/
def distinctTorusPairs (d m : ℕ) : Set (DiscreteTorus d m × DiscreteTorus d m) :=
  {uv | uv.1 ≠ uv.2}
private theorem distinctTorusPairs_finite (d m : ℕ) [NeZero m] :
    (distinctTorusPairs d m).Finite := Set.toFinite _
private theorem distinctTorusPairs_nonempty {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    (distinctTorusPairs d m).Nonempty := by
  have : Nontrivial (DiscreteTorus d m) := nontrivial_discreteTorus hd hm
  obtain ⟨u, v, huv⟩ := exists_pair_ne (DiscreteTorus d m); exact ⟨(u, v), huv⟩
private theorem card_offDiag_discreteTorus {d m : ℕ} [NeZero m] :
    ((Finset.univ : Finset (DiscreteTorus d m)).offDiag.card : ℝ) =
      (m ^ d : ℝ) * ((m ^ d : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, card_discreteTorus,
    Nat.cast_sub (Nat.le_mul_self (m ^ d)), Nat.cast_mul, Nat.cast_pow]; ring

/-- Rate-one exponential distribution `ProbabilityTheory.expMeasure 1` is a probability measure. -/
scoped instance instIsProbabilityMeasureExpOne :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

/-- Auxiliary probability measure on `TorusEdge d m → ℝ`: product of rate-one exponentials when
`m ≠ 0`, and a Dirac mass at `0` when `m = 0`. -/
noncomputable def canonicalEdgeMeasure (d m : ℕ) : Measure (TorusEdge d m → ℝ) :=
  if hm : m = 0 then Measure.dirac 0
  else let _ : NeZero m := ⟨hm⟩; Measure.pi fun _ : TorusEdge d m ↦ ProbabilityTheory.expMeasure 1

/-- `canonicalEdgeMeasure d m` is always a probability measure. -/
instance instIsProbabilityMeasureCanonicalEdgeMeasure (d m : ℕ) :
    IsProbabilityMeasure (canonicalEdgeMeasure d m) := by
  unfold canonicalEdgeMeasure; split_ifs with hm
  · infer_instance
  · let _ : NeZero m := ⟨hm⟩; infer_instance

/-- Auxiliary probability measure on `DiscreteTorus d m × DiscreteTorus d m`: uniform on distinct
pairs when `1 ≤ d` and `2 ≤ m`, and a Dirac mass at `(0, 0)` otherwise. -/
noncomputable def canonicalPairMeasure (d m : ℕ) :
    Measure (DiscreteTorus d m × DiscreteTorus d m) :=
  if _h : 1 ≤ d ∧ 2 ≤ m then ProbabilityTheory.uniformOn (distinctTorusPairs d m)
  else Measure.dirac (0, 0)

/-- `canonicalPairMeasure d m` is always a probability measure. -/
instance instIsProbabilityMeasureCanonicalPairMeasure (d m : ℕ) :
    IsProbabilityMeasure (canonicalPairMeasure d m) := by
  unfold canonicalPairMeasure; split_ifs with h
  · have : NeZero m := ⟨by omega⟩
    exact ProbabilityTheory.isProbabilityMeasure_uniformOn
      (distinctTorusPairs_finite d m) (distinctTorusPairs_nonempty h.1 h.2)
  · infer_instance

/-- Canonical product sample space `(TorusEdge d m → ℝ) × (DiscreteTorus d m × DiscreteTorus d m)`
carrying both the i.i.d. edge weights and the independent uniform distinct vertex pair. -/
abbrev CanonicalSampleSpace (d m : ℕ) : Type :=
  (TorusEdge d m → ℝ) × (DiscreteTorus d m × DiscreteTorus d m)

/-- Canonical probability measure `canonicalEdgeMeasure d m × canonicalPairMeasure d m`. -/
noncomputable def canonicalMeasure (d m : ℕ) : Measure (CanonicalSampleSpace d m) :=
  (canonicalEdgeMeasure d m).prod (canonicalPairMeasure d m)

/-- Product canonical sample measure `canonicalMeasure d m` is always a probability measure. -/
instance instIsProbabilityMeasureCanonicalMeasure (d m : ℕ) :
    IsProbabilityMeasure (canonicalMeasure d m) := by unfold canonicalMeasure; infer_instance

/-- Canonical exponential random variable on edge `e`. -/
def canonicalEdges {d m : ℕ} (e : TorusEdge d m) (ω : CanonicalSampleSpace d m) : ℝ := ω.1 e
/-- First canonical random torus vertex `U`. -/
def canonicalU {d m : ℕ} (ω : CanonicalSampleSpace d m) : DiscreteTorus d m := ω.2.1
/-- Second canonical random torus vertex `V`. -/
def canonicalV {d m : ℕ} (ω : CanonicalSampleSpace d m) : DiscreteTorus d m := ω.2.2

@[simp] theorem canonicalEdges_apply {d m : ℕ} (e : TorusEdge d m) (ω : CanonicalSampleSpace d m) :
    canonicalEdges e ω = ω.1 e := by rfl
@[simp] theorem canonicalU_apply {d m : ℕ} (ω : CanonicalSampleSpace d m) :
    canonicalU ω = ω.2.1 := by rfl
@[simp] theorem canonicalV_apply {d m : ℕ} (ω : CanonicalSampleSpace d m) :
    canonicalV ω = ω.2.2 := by rfl
theorem measurable_canonicalEdges {d m : ℕ} (e : TorusEdge d m) :
    Measurable (canonicalEdges (d := d) (m := m) e) :=
  (measurable_pi_apply e).comp measurable_fst
theorem measurable_canonicalU {d m : ℕ} : Measurable (canonicalU (d := d) (m := m)) :=
  measurable_fst.comp measurable_snd
theorem measurable_canonicalV {d m : ℕ} : Measurable (canonicalV (d := d) (m := m)) :=
  measurable_snd.comp measurable_snd

theorem isIidRateOneExp_canonicalEdges {d m : ℕ} [NeZero m] :
    IsIidRateOneExp (canonicalMeasure d m) (canonicalEdges (d := d) (m := m)) := by
  let μE : Measure (TorusEdge d m → ℝ) :=
    Measure.pi fun _ : TorusEdge d m ↦ ProbabilityTheory.expMeasure 1
  have hμE_eq : canonicalMeasure d m = μE.prod (canonicalPairMeasure d m) := by
    simp [canonicalMeasure, canonicalEdgeMeasure, NeZero.ne m, μE]
  have hfst : MeasurePreserving Prod.fst (μE.prod (canonicalPairMeasure d m)) μE :=
    MeasureTheory.measurePreserving_fst
  have heval : ∀ e : TorusEdge d m,
      MeasurePreserving (Function.eval e) μE (ProbabilityTheory.expMeasure 1) :=
    fun e ↦ MeasureTheory.measurePreserving_eval
      (μ := fun _ : TorusEdge d m ↦ ProbabilityTheory.expMeasure 1) e
  constructor
  · rw [hμE_eq, ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun e ↦ (measurable_canonicalEdges e).aemeasurable)]
    have hmap_all : (μE.prod (canonicalPairMeasure d m)).map
        (fun ω e ↦ canonicalEdges e ω) = μE := hfst.map_eq
    rw [hmap_all]
    exact congrArg Measure.pi (funext fun e ↦ ((heval e).comp hfst).map_eq.symm)
  · intro e; rw [hμE_eq]; exact ((heval e).comp hfst).hasLaw

theorem isUniformDistinctPair_canonicalUV {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    IsUniformDistinctPair (canonicalMeasure d m)
      (canonicalU (d := d) (m := m)) (canonicalV (d := d) (m := m)) := by
  have : NeZero m := ⟨by omega⟩
  have hpair_eq : canonicalPairMeasure d m =
      ProbabilityTheory.uniformOn (distinctTorusPairs d m) := by simp [canonicalPairMeasure, hd, hm]
  have hsnd : MeasurePreserving Prod.snd
      ((canonicalEdgeMeasure d m).prod (canonicalPairMeasure d m)) (canonicalPairMeasure d m) :=
    MeasureTheory.measurePreserving_snd
  refine ⟨measurable_canonicalU, measurable_canonicalV, ?_, ?_⟩
  · rw [ae_iff]; unfold canonicalMeasure
    have hpre : {ω : CanonicalSampleSpace d m | ¬canonicalU ω ≠ canonicalV ω} =
        Prod.snd ⁻¹' (distinctTorusPairs d m)ᶜ := by
      ext ω; simp [canonicalU, canonicalV, distinctTorusPairs]
    rw [hpre,
      hsnd.measure_preimage (distinctTorusPairs_finite d m).measurableSet.compl.nullMeasurableSet,
      hpair_eq]
    have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (distinctTorusPairs d m)) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn
        (distinctTorusPairs_finite d m) (distinctTorusPairs_nonempty hd hm)
    rw [prob_compl_eq_zero_iff (distinctTorusPairs_finite d m).measurableSet]
    exact ProbabilityTheory.uniformOn_self
      (distinctTorusPairs_finite d m) (distinctTorusPairs_nonempty hd hm)
  · intro u v huv; unfold canonicalMeasure
    have hpre : {ω : CanonicalSampleSpace d m | canonicalU ω = u ∧ canonicalV ω = v} =
        Prod.snd ⁻¹' {(u, v)} := by ext ω; simp [canonicalU, canonicalV, Prod.ext_iff]
    rw [hpre, measureReal_def,
      hsnd.measure_preimage (measurableSet_singleton (u, v)).nullMeasurableSet, hpair_eq]
    let S : Finset (DiscreteTorus d m × DiscreteTorus d m) :=
      (Finset.univ : Finset (DiscreteTorus d m)).offDiag
    have hS_coe : (S : Set (DiscreteTorus d m × DiscreteTorus d m)) = distinctTorusPairs d m := by
      ext x; simp [S, distinctTorusPairs]
    have hmemS : (u, v) ∈ S := Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩
    have hsing_coe : (({(u, v)} : Finset (DiscreteTorus d m × DiscreteTorus d m)) :
        Set (DiscreteTorus d m × DiscreteTorus d m)) = {(u, v)} := by simp
    rw [← hS_coe, ← hsing_coe, ProbabilityTheory.uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hmemS), Finset.card_singleton,
      Nat.cast_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
      card_offDiag_discreteTorus]

theorem indepFun_canonicalUV_canonicalEdges {d m : ℕ} :
    ProbabilityTheory.IndepFun
      (fun ω : CanonicalSampleSpace d m ↦ (canonicalU ω, canonicalV ω))
      (fun ω : CanonicalSampleSpace d m ↦ fun e ↦ canonicalEdges e ω)
      (canonicalMeasure d m) :=
  (ProbabilityTheory.indepFun_prod (μ := canonicalEdgeMeasure d m)
    (ν := canonicalPairMeasure d m) measurable_id measurable_id).symm

end Papers.arxiv_2311_16088
