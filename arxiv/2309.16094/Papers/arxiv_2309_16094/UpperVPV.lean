module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.VectorPartitions

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Small Partition Tables and Upper VPV Identities (`\eqref{21.27i}`)

This module formalizes exact small-value partition counts (`0 ≤ n ≤ 7`) and the Section 2
Upper VPV lattice-cone generating function identities (`\eqref{21.27i}`) of Geoffrey B. Campbell's
*Visible Point Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`) in Lean
with standard Lean axioms. Two-line `2D`/`3D` generating series and `z ≤ 15` coefficient grids are
in `Papers/arxiv_2309_16094/TwoLineGrids.lean`.

## Main declarations

- **Small partition evaluations**:
  - `Papers.arxiv_2309_16094.card_distincts_lt_eight`: `D(0)..D(7) = 1, 1, 1, 2, 2, 3, 4, 5`.
  - `Papers.arxiv_2309_16094.card_partition_lt_eight`: `p(0)..p(7) = 1, 1, 2, 3, 5, 7, 11, 15`.
- **Upper VPV identity (`\eqref{21.27i}`)**:
  - `Papers.arxiv_2309_16094.UpperCone2D`, `Papers.arxiv_2309_16094.UpperLat2D`,
    `Papers.arxiv_2309_16094.PrimUpper2D`, `Papers.arxiv_2309_16094.upperLatEquivPrimProd`,
    `Papers.arxiv_2309_16094.upperVPV2DSeries`: the 2D upper-triangle cone `1 ≤ x ≤ y`,
    primitive-ray factorization, and generating series $\sum p_{(a \mid b)} y^a z^b$.
  - `Papers.arxiv_2309_16094.hasProd_upperVPV2D_lat`,
    `Papers.arxiv_2309_16094.hasProd_upperVPV2D_prim`,
    `Papers.arxiv_2309_16094.tprod_upperVPV2D_complex`,
    `Papers.arxiv_2309_16094.tprod_upperVPV2D_prim_complex`,
    `Papers.arxiv_2309_16094.upperVPV2D_small_values`: formal and complex analytic Upper VPV
    Euler products over `UpperLat2D` and grouped by `PrimUpper2D`, plus small-value witnesses.

## Source correspondence

- Section 2 (`\eqref{21.27i}`): Upper VPV formal and complex infinite products and `p_{(a | b)}`.

## Formalization Notes

- None in the formal/analytic Upper VPV identity statements; the typo `(y^2 z^3)^{n_3}` in the
  intermediate expansion of `\eqref{21.27i}` is avoided by the grouped `PrimUpper2D` product.
-/

public section

namespace Papers.arxiv_2309_16094

open PaperLib
open scoped BigOperators Finset PowerSeries Topology

/-! ### Small Integer Partition Evaluations (`0 ≤ n ≤ 7`) -/

section SmallPartitionValues

open scoped PowerSeries.WithPiTopology

private lemma coeff_prod_one_add_gt_eq_zero {R : Type*} [CommRing R] (s : Finset ℕ+) {n : ℕ}
    (hs : ∀ k ∈ s, n < (k : ℕ)) :
    ∀ m ≤ n, ((∏ k ∈ s, ((1 : R⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff m) =
      if m = 0 then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => intro m _; simp [PowerSeries.coeff_one]
  | insert a s ha ih =>
    intro m hm
    have ha_gt : n < (a : ℕ) := hs a (Finset.mem_insert_self a s)
    have hs_gt : ∀ k ∈ s, n < (k : ℕ) := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha, add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
    have hzero : (if (a : ℕ) ≤ m then (∏ k ∈ s, ((1 : R⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff
        (m - (a : ℕ)) else 0) = 0 := ite_eq_right (fun hle ↦ by omega)
    rw [hzero, add_zero]
    exact ih hs_gt m hm

private def toPNatBase (k : {k : ℕ // k ∈ Finset.Icc 1 7}) : ℕ+ :=
  ⟨k.1, (Finset.mem_Icc.mp k.2).1⟩

private def pnatIccBase : Finset ℕ+ :=
  (Finset.Icc 1 7).attach.image toPNatBase

private lemma mem_pnatIccBase {k : ℕ+} : k ∈ pnatIccBase ↔ (k : ℕ) ≤ 7 := by
  dsimp only [pnatIccBase]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, _, rfl⟩; exact (Finset.mem_Icc.mp m.2).2
  · intro hk
    exact ⟨⟨k.1, Finset.mem_Icc.mpr ⟨k.pos, hk⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma card_distincts_eq_poly_coeff (n : ℕ) (hn : n ≤ 7) :
    (#(Nat.Partition.distincts n) : ℤ) =
      (∏ k ∈ Finset.Icc 1 7, ((1 : Polynomial ℤ) + Polynomial.X ^ k)).coeff n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let f : ℤ⟦X⟧ := distinctPartitionSeries ℤ
  have hprod := hasProd_pnat_distinctPartitionSeries ℤ
  have hcont : Continuous (PowerSeries.coeff (R := ℤ) n) :=
    PowerSeries.WithPiTopology.continuous_coeff ℤ n
  have htend := (hcont.tendsto f).comp hprod
  have hev := Filter.eventually_atTop.mp (htend ((isOpen_discrete {f.coeff n}).mem_nhds rfl))
  obtain ⟨s₀, hs₀⟩ := hev
  let base : Finset ℕ+ := pnatIccBase
  let s : Finset ℕ+ := base ∪ s₀
  have hs_eq : (∏ k ∈ s, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff n = f.coeff n := by
    simpa [Function.comp_def] using hs₀ s Finset.subset_union_right
  have hsub : base ⊆ s := Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub, PowerSeries.coeff_mul] at hs_eq
  have hsdiff : ∀ k ∈ s \ base, n < (k : ℕ) := fun k hk ↦ by
    rw [Finset.mem_sdiff] at hk
    by_contra! hle
    exact hk.2 (mem_pnatIccBase.mpr (hle.trans hn))
  have hsum_eq : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∏ k ∈ s \ base, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff x.1 *
      (∏ k ∈ base, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff x.2) =
      (∏ k ∈ base, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ))).coeff n := by
    rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
    · rw [coeff_prod_one_add_gt_eq_zero _ hsdiff 0 (Nat.zero_le n), ite_eq_left rfl, one_mul]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have ha0 : a ≠ 0 := fun ha ↦ hne (Prod.ext ha (by omega))
      rw [coeff_prod_one_add_gt_eq_zero _ hsdiff a (by omega), ite_eq_right ha0, zero_mul]
  rw [hsum_eq] at hs_eq
  have hbase_eq : (∏ k ∈ base, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ))) =
      ((∏ k ∈ Finset.Icc 1 7, ((1 : Polynomial ℤ) + Polynomial.X ^ k) : Polynomial ℤ) :
        ℤ⟦X⟧) := by
    change _ = Polynomial.coeToPowerSeries.ringHom
      (∏ k ∈ Finset.Icc 1 7, ((1 : Polynomial ℤ) + Polynomial.X ^ k))
    rw [map_prod]
    refine Finset.prod_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · exact Finset.mem_Icc.mpr ⟨k.pos, mem_pnatIccBase.mp hk⟩
    · exact ⟨⟨k, (Finset.mem_Icc.mp hk).1⟩, mem_pnatIccBase.mpr (Finset.mem_Icc.mp hk).2, rfl⟩
    · change (1 : ℤ⟦X⟧) + PowerSeries.X ^ (k : ℕ) =
          (((1 : Polynomial ℤ) + Polynomial.X ^ (k : ℕ) : Polynomial ℤ) : ℤ⟦X⟧)
      simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hbase_eq, Polynomial.coeff_coe] at hs_eq
  simpa only [f, coeff_distinctPartitionSeries] using hs_eq.symm

private def distinctStep : ℕ → Fin 8 → ℤ
  | 0, n => if n.1 = 0 then 1 else 0
  | m + 1, n => distinctStep m n +
      if m + 1 ≤ n.1 then distinctStep m ⟨n.1 - (m + 1), by omega⟩ else 0

private lemma coeff_prod_Icc_eq_distinctStep (m : ℕ) (n : Fin 8) :
    (∏ k ∈ Finset.Icc 1 m, ((1 : Polynomial ℤ) + Polynomial.X ^ k)).coeff n.1 =
      distinctStep m n := by
  induction m generalizing n with
  | zero =>
    rw [distinctStep, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty,
      Polynomial.coeff_one]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_comm, add_mul, one_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', distinctStep, ih n]
    congr 1
    split_ifs with h
    · exact ih ⟨n.1 - (m + 1), by omega⟩
    · rfl

/-- Exact values of `Nat.Partition.distincts` counts `D(0)..D(7) = 1, 1, 1, 2, 2, 3, 4, 5`. -/
theorem card_distincts_lt_eight (n : Fin 8) :
    #(Nat.Partition.distincts (n : ℕ)) = ![1, 1, 1, 2, 2, 3, 4, 5] n := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [card_distincts_eq_poly_coeff n (by omega), coeff_prod_Icc_eq_distinctStep 7 n]
  fin_cases n <;> decide

private lemma card_partition_step {m : ℕ} (hm : 1 ≤ m) (s : Finset ℤ)
    (hs : (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ m) = s)
    (v : ℕ)
    (hsum : (∑ k ∈ s, Int.negOnePow (k - 1) * (Fintype.card (m - pentagonal k).Partition : ℤ)) =
      (v : ℤ)) :
    Fintype.card m.Partition = v := by
  have hr := Nat.Partition.card_partition_eq_sum_pentagonal hm
  rw [hs, hsum] at hr
  omega

/-- Exact values of unrestricted partition counts `p(0)..p(7) = 1, 1, 2, 3, 5, 7, 11, 15`. -/
theorem card_partition_lt_eight (n : Fin 8) :
    Fintype.card (n : ℕ).Partition = ![1, 1, 2, 3, 5, 7, 11, 15] n := by
  have h0 : Fintype.card (0 : ℕ).Partition = 1 := Fintype.card_unique
  have hp1 : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
  have hpn1 : pentagonal (-1) = 2 := by rw [pentagonal_def]; decide
  have hp2 : pentagonal 2 = 5 := by rw [pentagonal_def]; decide
  have hpn2 : pentagonal (-2) = 7 := by rw [pentagonal_def]; decide
  have hf_eval : ∀ (m : ℕ) (s : Finset ℤ),
      (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k ≠ 0 ∧ (k * (3 * k - 1) / 2).toNat ≤ m) = s →
      (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ m) = s := by
    intro m s hs; simpa [pentagonal_def] using hs
  have h1 : Fintype.card (1 : ℕ).Partition = 1 := by
    refine card_partition_step (by decide) {1} (hf_eval 1 {1} (by decide)) 1 ?_
    simp only [Finset.sum_singleton, hp1, sub_self, h0]; decide
  have h2 : Fintype.card (2 : ℕ).Partition = 2 := by
    refine card_partition_step (by decide) {-1, 1} (hf_eval 2 {-1, 1} (by decide)) 2 ?_
    rw [Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, sub_self, h0, h1]; decide
  have h3 : Fintype.card (3 : ℕ).Partition = 3 := by
    refine card_partition_step (by decide) {-1, 1} (hf_eval 3 {-1, 1} (by decide)) 3 ?_
    rw [Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, h1, h2]; decide
  have h4 : Fintype.card (4 : ℕ).Partition = 5 := by
    refine card_partition_step (by decide) {-1, 1} (hf_eval 4 {-1, 1} (by decide)) 5 ?_
    rw [Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, h2, h3]; decide
  have h5 : Fintype.card (5 : ℕ).Partition = 7 := by
    refine card_partition_step (by decide) {-1, 1, 2} (hf_eval 5 {-1, 1, 2} (by decide)) 7 ?_
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, hp2, sub_self, h0, h3, h4]; decide
  have h6 : Fintype.card (6 : ℕ).Partition = 11 := by
    refine card_partition_step (by decide) {-1, 1, 2} (hf_eval 6 {-1, 1, 2} (by decide)) 11 ?_
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, hp2, h1, h4, h5]; decide
  have h7 : Fintype.card (7 : ℕ).Partition = 15 := by
    refine card_partition_step (by decide) {-2, -1, 1, 2}
      (hf_eval 7 {-2, -1, 1, 2} (by decide)) 15 ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hp1, hpn1, hp2, hpn2, sub_self, h0, h2, h5, h6]; decide
  fin_cases n <;> simp [h2, h3, h4, h5, h6, h7]

end SmallPartitionValues

/-! ### Upper VPV Lattice Cone and Products (`\eqref{21.27i}`) -/

section UpperVPV

/-- Upper 2D cone of positive integer lattice vectors `1 ≤ x ≤ y`. -/
@[expose] def UpperCone2D : Set (Fin 2 → ℕ) :=
  {v | 1 ≤ v 0 ∧ v 0 ≤ v 1}

/-- Definitional unfolding of `UpperCone2D`. -/
theorem upperCone2D_def : UpperCone2D = {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ v 0 ≤ v 1} := rfl

/-- Membership characterization for `UpperCone2D`. -/
@[simp, grind =]
theorem mem_upperCone2D_iff {v : Fin 2 → ℕ} : v ∈ UpperCone2D ↔ 1 ≤ v 0 ∧ v 0 ≤ v 1 := Iff.rfl

/-- Zero does not belong to `UpperCone2D`. -/
theorem zero_notMem_upperCone2D : (0 : Fin 2 → ℕ) ∉ UpperCone2D := by simp [UpperCone2D]

/-- Index type of integer lattice points `1 ≤ a ≤ b` in `UpperCone2D`. -/
@[expose] def UpperLat2D : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2}
  deriving DecidableEq

/-- Index type of coprime primitive rays `1 ≤ a ≤ b` with `Nat.Coprime a b`. -/
@[expose] def PrimUpper2D : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2}
  deriving DecidableEq

/-- Canonical bijection `UpperLat2D ≃ PrimUpper2D × ℕ+` factoring `(a, b) = g • (a/g, b/g)` by
`g = gcd a b`. -/
def upperLatEquivPrimProd : UpperLat2D ≃ PrimUpper2D × ℕ+ where
  toFun p :=
    let g := Nat.gcd p.1.1 p.1.2
    have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left p.1.2 p.2.1
    have ha_dvd : g ∣ p.1.1 := Nat.gcd_dvd_left _ _
    have hcop : Nat.Coprime (p.1.1 / g) (p.1.2 / g) :=
      Nat.coprime_div_gcd_div_gcd (by omega)
    have h1 : 1 ≤ p.1.1 / g := Nat.div_pos (Nat.le_of_dvd p.2.1 ha_dvd) hg
    have h2 : p.1.1 / g ≤ p.1.2 / g := Nat.div_le_div_right p.2.2
    (⟨(p.1.1 / g, p.1.2 / g), h1, h2, hcop⟩, ⟨g, hg⟩)
  invFun q :=
    ⟨((q.2 : ℕ) * q.1.1.1, (q.2 : ℕ) * q.1.1.2),
      Nat.mul_pos q.2.pos q.1.2.1, Nat.mul_le_mul_left _ q.1.2.2.1⟩
  left_inv p := Subtype.ext <| Prod.ext
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1.1 p.1.2))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1.1 p.1.2))
  right_inv q := by
    have hgcd : Nat.gcd ((q.2 : ℕ) * q.1.1.1) ((q.2 : ℕ) * q.1.1.2) = q.2 := by
      rw [Nat.gcd_mul_left, q.1.2.2.2, mul_one]
    ext1
    · refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [hgcd]
    · exact Subtype.ext hgcd

/-- Generating series $\sum_{a, b \ge 0} p_{(a \mid b)} y^a z^b$ of vector partitions with parts
in `UpperCone2D`. -/
@[expose] noncomputable def upperVPV2DSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ (Nat.card (VectorPartition UpperCone2D (fun i ↦ e i)) : R)

/-- Evaluation of the coefficient `p_{(a | b)}` of `upperVPV2DSeries R`. -/
@[simp, grind =]
theorem coeff_upperVPV2DSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (upperVPV2DSeries R) =
      (Nat.card (VectorPartition UpperCone2D (fun i ↦ e i)) : R) := rfl

private lemma upperBox_natCard_eq (e : Fin 2 →₀ ℕ) (s : Finset UpperLat2D)
    (hs : ∀ p : UpperLat2D, p.1.1 ≤ e 0 → p.1.2 ≤ e 1 → p ∈ s) :
    Combinatorics.vectorPartitionCount (fun u : s ↦ ![u.1.1.1, u.1.1.2]) (fun k ↦ (e k : ℤ)) =
      Nat.card (VectorPartition UpperCone2D (fun i ↦ e i)) := by
  classical
  have hc : ∀ u : s, (![u.1.1.1, u.1.1.2] : Fin 2 → ℕ) ≠ 0 := fun u h ↦
    Nat.not_lt_zero _ (u.1.2.1.trans_eq (by simpa [Pi.zero_apply] using congrFun h 0))
  rw [natCard_vectorPartition_eq_vectorPartitionCount zero_notMem_upperCone2D,
    Combinatorics.vectorPartitionCount_natCast hc]
  let box := {u : Fin 2 → ℕ // u ∈ UpperCone2D ∧ ∀ i, u i ≤ e i}
  have hc_box : ∀ u : box, u.1 ≠ 0 := fun u hu ↦ zero_notMem_upperCone2D (hu ▸ u.2.1)
  let _ : Fintype box := @Fintype.ofFinite _ (finite_boxParts UpperCone2D (fun i ↦ e i))
  rw [Combinatorics.vectorPartitionCount_natCast hc_box]
  let emb : box → s := fun u ↦
    ⟨⟨(u.1 0, u.1 1), u.2.1⟩, hs ⟨(u.1 0, u.1 1), u.2.1⟩ (u.2.2 0) (u.2.2 1)⟩
  have hemb : Function.Injective emb := fun u₁ u₂ h ↦ Subtype.ext <| funext fun i ↦ by
    have h' := congrArg (fun x : s ↦ x.1.1) h
    fin_cases i
    · exact (Prod.ext_iff.mp h').1
    · exact (Prod.ext_iff.mp h').2
  have hvanish : ∀ (y : s →₀ ℕ), (∀ k, ∑ u : s, y u * ![u.1.1.1, u.1.1.2] k = e k) →
      ∀ u : s, u ∉ Set.range emb → y u = 0 := by
    intro y hy u hu
    by_contra hy0
    apply hu
    have h0 : y u * u.1.1.1 ≤ e 0 := by
      have hk := hy 0
      simpa using (Finset.single_le_sum (f := fun v : s ↦ y v * ![v.1.1.1, v.1.1.2] 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans_eq hk
    have h1 : y u * u.1.1.2 ≤ e 1 := by
      have hk := hy 1
      simpa using (Finset.single_le_sum (f := fun v : s ↦ y v * ![v.1.1.1, v.1.1.2] 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans_eq hk
    have hle0 : u.1.1.1 ≤ e 0 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hy0)).trans h0
    have hle1 : u.1.1.2 ≤ e 1 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hy0)).trans h1
    refine ⟨⟨![u.1.1.1, u.1.1.2], u.1.2, fun i ↦ by fin_cases i <;> simp [hle0, hle1]⟩,
      Subtype.ext (Subtype.ext (Prod.ext rfl rfl))⟩
  refine Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm (fun u ↦ y (emb u)), fun k ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        have hsum := Fintype.sum_of_injective emb hemb (f := fun b : box ↦ y (emb b) * b.1 k)
          (g := fun u : s ↦ y u * ![u.1.1.1, u.1.1.2] k)
          (fun u hu ↦ by rw [hvanish y hy u hu, zero_mul])
          (fun b ↦ by
            have hcol : (![b.1 0, b.1 1] : Fin 2 → ℕ) k = b.1 k := by fin_cases k <;> rfl
            simp [emb, hcol])
        exact hsum.trans (hy k)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.onFinset (Finset.univ.image emb)
        (fun u ↦ if h : ∃ b : box, emb b = u then x h.choose else 0)
        (fun u hu ↦ by
          by_cases h : ∃ b : box, emb b = u
          · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩
          · exact absurd (dite_eq_right h) hu), fun k ↦ by
        have hsum : (∑ u : s, (if h : ∃ b : box, emb b = u then x h.choose else 0) *
            ![u.1.1.1, u.1.1.2] k) = ∑ b : box, x b * b.1 k := by
          refine (Fintype.sum_of_injective emb hemb (f := fun b : box ↦ x b * b.1 k)
            (g := fun u : s ↦ (if h : ∃ b : box, emb b = u then x h.choose else 0) *
              ![u.1.1.1, u.1.1.2] k)
            (fun u hu ↦ by
              have hnot : ¬ ∃ b : box, emb b = u := fun hex ↦ hu hex
              rw [dite_eq_right hnot, zero_mul])
            fun b ↦ ?_).symm
          have hex : ∃ b' : box, emb b' = emb b := ⟨b, rfl⟩
          rw [dite_eq_left hex, hemb hex.choose_spec]
          have hcol : (![b.1 0, b.1 1] : Fin 2 → ℕ) k = b.1 k := by fin_cases k <;> rfl
          rw [hcol]
        simpa [Finsupp.onFinset_apply] using hsum.trans (hx k)⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| Finsupp.ext fun u ↦ by
        simp only [Finsupp.onFinset_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs with h
        · rw [h.choose_spec]
        · exact (hvanish y hy u h).symm
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun b ↦ by
        have hex : ∃ b' : box, emb b' = emb b := ⟨b, rfl⟩
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.onFinset_apply,
          dite_eq_left hex]
        exact congrArg x (hemb hex.choose_spec) }

section UpperVPVFormal

open scoped MvPowerSeries.WithPiTopology

private def toUpperLat {N₁ N₂ : ℕ}
    (p : {p : ℕ × ℕ // p ∈ (Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂).filter fun q ↦ q.1 ≤ q.2}) :
    UpperLat2D :=
  ⟨p.1, (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).1,
    (Finset.mem_filter.mp p.2).2⟩

private def toPrimUpper {N₁ N₂ : ℕ}
    (p : {p : ℕ × ℕ // p ∈ (Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂).filter
      fun q ↦ q.1 ≤ q.2 ∧ Nat.Coprime q.1 q.2}) : PrimUpper2D :=
  ⟨p.1, (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).1,
    (Finset.mem_filter.mp p.2).2.1, (Finset.mem_filter.mp p.2).2.2⟩

private def toPNat {N : ℕ} (n : {n : ℕ // n ∈ Finset.Icc 1 N}) : ℕ+ :=
  ⟨n.1, (Finset.mem_Icc.mp n.2).1⟩

/-- Formal Upper VPV infinite product over `UpperLat2D` (`\eqref{21.27i}`) in
`MvPowerSeries (Fin 2) R`. -/
theorem hasProd_upperVPV2D_lat (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun p : UpperLat2D ↦ MvPowerSeries.rayGeomSeries R (finsuppOfVec ![p.1.1, p.1.2]))
      (upperVPV2DSeries R) := by
  rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  let B : Finset UpperLat2D :=
    ((Finset.Icc 1 (e 0) ×ˢ Finset.Icc 1 (e 1)).filter fun p ↦ p.1 ≤ p.2).attach.image toUpperLat
  have hB : ∀ p : UpperLat2D, p.1.1 ≤ e 0 → p.1.2 ≤ e 1 → p ∈ B := fun p h0 h1 ↦ by
    dsimp only [B]
    rw [Finset.mem_image]
    have hmem : p.1 ∈ (Finset.Icc 1 (e 0) ×ˢ Finset.Icc 1 (e 1)).filter fun q ↦ q.1 ≤ q.2 := by
      simp [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, p.2.1, p.2.2, h0, h1,
        p.2.1.trans p.2.2]
    exact ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  change Filter.Tendsto (fun s : Finset UpperLat2D ↦
      MvPowerSeries.coeff e (∏ p ∈ s, MvPowerSeries.rayGeomSeries R (finsuppOfVec ![p.1.1, p.1.2])))
    Filter.atTop (nhds (MvPowerSeries.coeff e (upperVPV2DSeries R)))
  refine tendsto_atTop_of_eventually_const (i₀ := B) fun s hs ↦ ?_
  have hs_full : ∀ p : UpperLat2D, p.1.1 ≤ e 0 → p.1.2 ≤ e 1 → p ∈ s :=
    fun p h0 h1 ↦ hs (hB p h0 h1)
  have hprod : (∏ p ∈ s, MvPowerSeries.rayGeomSeries R (finsuppOfVec ![p.1.1, p.1.2])) =
      MvPowerSeries.vectorPartitionSeries R (fun u : s ↦ ![u.1.1.1, u.1.1.2]) := by
    rw [MvPowerSeries.vectorPartitionSeries_eq_prod_geom R (fun u h ↦
      Nat.not_lt_zero _ (u.1.2.1.trans_eq (by simpa [Pi.zero_apply] using congrFun h 0)))]
    exact (Finset.prod_coe_sort s fun u ↦
      MvPowerSeries.rayGeomSeries R (finsuppOfVec ![u.1.1, u.1.2])).symm
  rw [hprod, MvPowerSeries.vectorPartitionSeries_coeff, upperBox_natCard_eq e s hs_full,
    coeff_upperVPV2DSeries]

private def pnatIcc (N : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 N).attach.image toPNat

private lemma mem_pnatIcc {N : ℕ} {n : ℕ+} : n ∈ pnatIcc N ↔ (n : ℕ) ≤ N := by
  dsimp only [pnatIcc]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, _, rfl⟩; exact (Finset.mem_Icc.mp m.2).2
  · intro hn
    exact ⟨⟨n.1, Finset.mem_Icc.mpr ⟨n.pos, hn⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma coeff_rayPartitionSeries_eq_prod_pnatIcc {R : Type*} [CommRing R]
    (d : PrimUpper2D) {e f : Fin 2 →₀ ℕ} (hf : f ≤ e) :
    MvPowerSeries.coeff f (rayPartitionSeries R ![d.1.1, d.1.2]) =
      MvPowerSeries.coeff f (∏ n ∈ pnatIcc (e 1 + 1),
        MvPowerSeries.rayGeomSeries R (finsuppOfVec (n.1 • ![d.1.1, d.1.2]))) := by
  let S := pnatIcc (e 1 + 1)
  have hc : ∀ n : S, (n.1.1 • ![d.1.1, d.1.2] : Fin 2 → ℕ) ≠ 0 := fun n h ↦ by
    have h0 := congrFun h 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at h0
    exact (Nat.mul_pos n.1.pos d.2.1).ne' h0
  have hprod : (∏ n ∈ S, MvPowerSeries.rayGeomSeries R (finsuppOfVec (n.1 • ![d.1.1, d.1.2]))) =
      MvPowerSeries.vectorPartitionSeries R (fun n : S ↦ n.1.1 • ![d.1.1, d.1.2]) := by
    rw [MvPowerSeries.vectorPartitionSeries_eq_prod_geom R hc]
    exact (Finset.prod_coe_sort S fun n ↦
      MvPowerSeries.rayGeomSeries R (finsuppOfVec (n.1 • ![d.1.1, d.1.2]))).symm
  rw [hprod, MvPowerSeries.vectorPartitionSeries_coeff]
  have hd_ne : (![d.1.1, d.1.2] : Fin 2 → ℕ) ≠ 0 := fun h ↦
    Nat.not_lt_zero _ (d.2.1.trans_eq (by simpa [Pi.zero_apply] using congrFun h 0))
  change (Nat.card (VectorPartition (raySet ![d.1.1, d.1.2]) (fun i ↦ f i)) : R) = _
  rw [Combinatorics.vectorPartitionCount_natCast hc]
  congr 1
  by_cases hray : ∃ k : ℕ, (fun i ↦ f i) = k • ![d.1.1, d.1.2]
  · obtain ⟨k, hk⟩ := hray
    have hk_le : k ≤ e 1 := by
      have h1 : f 1 = k * d.1.2 := by simpa using congrFun hk 1
      have hf1 : f 1 ≤ e 1 := hf 1
      have hd2 : 1 ≤ d.1.2 := d.2.1.trans d.2.2.1
      nlinarith
    have hbij : {x : S →₀ ℕ //
          ∀ i, ∑ n : S, x n * (n.1.1 • ![d.1.1, d.1.2]) i = (k • ![d.1.1, d.1.2]) i} ≃
        k.Partition :=
      { toFun := fun ⟨x, hx⟩ ↦
          { parts := ∑ n : S, Multiset.replicate (x n) n.1.1
            parts_pos := fun {m} hm ↦ by
              rw [Multiset.mem_sum] at hm
              obtain ⟨n, _, hn⟩ := hm
              rw [Multiset.mem_replicate] at hn
              exact hn.2 ▸ n.1.pos
            parts_sum := by
              have h0 := hx 0
              simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
              have hsum : (∑ n : S, Multiset.replicate (x n) n.1.1).sum =
                  ∑ n : S, x n * n.1.1 := by
                simp [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
              rw [hsum]
              exact Nat.eq_of_mul_eq_mul_right d.2.1
                (by simpa [Finset.sum_mul, mul_assoc] using h0) }
        invFun := fun p ↦
          ⟨Finsupp.onFinset Finset.univ (fun n : S ↦ p.parts.count n.1.1)
            (fun _ _ ↦ Finset.mem_univ _), fun i ↦ by
              simp only [Finsupp.onFinset_apply]
              have hparts : (∑ n : S, p.parts.count n.1.1 * n.1.1) = k := by
                have h1 : (∑ n : S, p.parts.count n.1.1 * n.1.1) =
                    ∑ m ∈ Finset.Icc 1 (e 1 + 1), p.parts.count m * m :=
                  Finset.sum_bij (fun n _ ↦ n.1.1)
                    (fun n _ ↦ Finset.mem_Icc.mpr ⟨n.1.pos, mem_pnatIcc.mp n.2⟩)
                    (fun a _ b _ h ↦ Subtype.ext (Subtype.ext h))
                    (fun m hm ↦ let hm1 := (Finset.mem_Icc.mp hm).1;
                      ⟨⟨⟨m, hm1⟩, mem_pnatIcc.mpr (Finset.mem_Icc.mp hm).2⟩,
                        Finset.mem_univ _, rfl⟩)
                    (fun _ _ ↦ rfl)
                have h2 : ∑ m ∈ p.parts.toFinset, p.parts.count m * m =
                    ∑ m ∈ Finset.Icc 1 (e 1 + 1), p.parts.count m * m := by
                  refine Finset.sum_subset (fun m hm ↦ Finset.mem_Icc.mpr
                    ⟨p.parts_pos (Multiset.mem_toFinset.mp hm),
                      (Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hm)).trans
                        (by omega)⟩) fun m _ hm ↦ ?_
                  rw [Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hm),
                    zero_mul]
                rw [h1, ← h2]
                have hsum := Finset.sum_multiset_map_count p.parts id
                simp only [Multiset.map_id', id_eq, smul_eq_mul] at hsum
                rw [← hsum, p.parts_sum]
              calc ∑ n : S, p.parts.count n.1.1 * (n.1.1 • ![d.1.1, d.1.2]) i
                  = (∑ n : S, p.parts.count n.1.1 * n.1.1) * ![d.1.1, d.1.2] i := by
                    simp [Finset.sum_mul, mul_assoc]
                _ = k * ![d.1.1, d.1.2] i := by rw [hparts]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun n ↦ by
          simp only [Finsupp.onFinset_apply, Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hm
            exact ite_eq_right (fun heq ↦ hm (Subtype.ext (Subtype.ext heq)))
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        right_inv := fun p ↦ Nat.Partition.ext <| Multiset.ext.mpr fun m ↦ by
          simp only [Finsupp.onFinset_apply, Multiset.count_sum', Multiset.count_replicate]
          by_cases hm : m ∈ p.parts
          · have hmem : (⟨m, p.parts_pos hm⟩ : ℕ+) ∈ S :=
              mem_pnatIcc.mpr ((Nat.Partition.le_of_mem_parts hm).trans (by omega))
            rw [Finset.sum_eq_single ⟨⟨m, p.parts_pos hm⟩, hmem⟩]
            · simp
            · intro n _ hn
              exact ite_eq_right (fun heq ↦ hn (Subtype.ext (Subtype.ext heq)))
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Multiset.count_eq_zero.mpr hm]
            refine Finset.sum_eq_zero fun n _ ↦ ?_
            split_ifs with heq
            · rw [heq, Multiset.count_eq_zero.mpr hm]
            · rfl }
    have hcard_rhs : Nat.card {x : S →₀ ℕ //
          ∀ i, ∑ n : S, x n * (n.1.1 • ![d.1.1, d.1.2]) i = f i} =
        Fintype.card k.Partition := by
      have hcongr : ∀ i, f i = (k • ![d.1.1, d.1.2]) i := fun i ↦ congrFun hk i
      simp only [hcongr]
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card]
    rw [hk, natCard_rayVectorPartition hd_ne k, hcard_rhs]
  · push Not at hray
    rw [natCard_rayVectorPartition_eq_zero_of_notMem hd_ne hray]
    symm
    have hempty : IsEmpty {x : S →₀ ℕ //
        ∀ i, ∑ n : S, x n * (n.1.1 • ![d.1.1, d.1.2]) i = f i} :=
      ⟨fun ⟨x, hx⟩ ↦ hray (∑ n : S, x n * n.1.1) (funext fun i ↦ by
        have h := hx i
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at h ⊢
        exact h.symm)⟩
    exact Nat.card_of_isEmpty

private lemma upperLatEquivPrimProd_symm_eq (d : PrimUpper2D) (n : ℕ+) :
    (upperLatEquivPrimProd.symm (d, n)).1 = ((n : ℕ) * d.1.1, (n : ℕ) * d.1.2) := rfl

/-- Grouped formal Upper VPV infinite product over primitive rays `PrimUpper2D`
(`\eqref{21.27i}`). -/
theorem hasProd_upperVPV2D_prim (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun d : PrimUpper2D ↦ rayPartitionSeries R ![d.1.1, d.1.2])
      (upperVPV2DSeries R) := by
  rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  let B₀ : Finset PrimUpper2D :=
    ((Finset.Icc 1 (e 0) ×ˢ Finset.Icc 1 (e 1)).filter
      fun p ↦ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2).attach.image toPrimUpper
  change Filter.Tendsto (fun s₀ : Finset PrimUpper2D ↦
      MvPowerSeries.coeff e (∏ d ∈ s₀, rayPartitionSeries R ![d.1.1, d.1.2]))
    Filter.atTop (nhds (MvPowerSeries.coeff e (upperVPV2DSeries R)))
  refine tendsto_atTop_of_eventually_const (i₀ := B₀) fun s₀ hs₀ ↦ ?_
  let N := e 1 + 1
  let G : PrimUpper2D → MvPowerSeries (Fin 2) R := fun d ↦
    ∏ n ∈ pnatIcc N, MvPowerSeries.rayGeomSeries R (finsuppOfVec (n.1 • ![d.1.1, d.1.2]))
  have hprod_eq : MvPowerSeries.coeff e (∏ d ∈ s₀, rayPartitionSeries R ![d.1.1, d.1.2]) =
      MvPowerSeries.coeff e (∏ d ∈ s₀, G d) := by
    rw [MvPowerSeries.coeff_prod, MvPowerSeries.coeff_prod]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun d hd ↦ ?_
    have hle : l d ≤ e := by
      have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
      rw [← hsum]
      exact Finset.single_le_sum (f := l) (fun _ _ ↦ bot_le) hd
    exact coeff_rayPartitionSeries_eq_prod_pnatIcc d hle
  let toLat : PrimUpper2D × ℕ+ → UpperLat2D := fun q ↦ upperLatEquivPrimProd.symm q
  let sLat : Finset UpperLat2D := (s₀ ×ˢ pnatIcc N).image toLat
  have hprod_G : (∏ d ∈ s₀, G d) =
      ∏ p ∈ sLat, MvPowerSeries.rayGeomSeries R (finsuppOfVec ![p.1.1, p.1.2]) := by
    rw [Finset.prod_image (fun a _ b _ h ↦ upperLatEquivPrimProd.symm.injective h),
      Finset.prod_product]
    refine Finset.prod_congr rfl fun d _ ↦ Finset.prod_congr rfl fun n _ ↦ ?_
    congr 2
    ext i; fin_cases i
    · change (n : ℕ) * d.1.1 = (toLat (d, n)).1.1
      dsimp only [toLat]; rw [upperLatEquivPrimProd_symm_eq]
    · change (n : ℕ) * d.1.2 = (toLat (d, n)).1.2
      dsimp only [toLat]; rw [upperLatEquivPrimProd_symm_eq]
  have hsLat : ∀ p : UpperLat2D, p.1.1 ≤ e 0 → p.1.2 ≤ e 1 → p ∈ sLat := fun p h0 h1 ↦ by
    dsimp only [sLat]
    rw [Finset.mem_image]
    refine ⟨upperLatEquivPrimProd p, Finset.mem_product.mpr ⟨hs₀ ?_, mem_pnatIcc.mpr ?_⟩,
      upperLatEquivPrimProd.symm_apply_apply p⟩
    · dsimp only [B₀]
      rw [Finset.mem_image]
      let hd := (upperLatEquivPrimProd p).1
      let hn := (upperLatEquivPrimProd p).2
      have hpa : p.1.1 = hn.1 * hd.1.1 := by
        dsimp only [hd, hn, upperLatEquivPrimProd]
        exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1.1 p.1.2)).symm
      have hpb : p.1.2 = hn.1 * hd.1.2 := by
        dsimp only [hd, hn, upperLatEquivPrimProd]
        exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1.1 p.1.2)).symm
      have ha_le : hd.1.1 ≤ e 0 := (Nat.le_mul_of_pos_left _ hn.pos).trans (hpa ▸ h0)
      have hb_le : hd.1.2 ≤ e 1 := (Nat.le_mul_of_pos_left _ hn.pos).trans (hpb ▸ h1)
      exact ⟨⟨hd.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd.2.1, ha_le⟩, Finset.mem_Icc.mpr ⟨hd.2.1.trans hd.2.2.1, hb_le⟩⟩,
        hd.2.2.1, hd.2.2.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · have hgcd : Nat.gcd p.1.1 p.1.2 ≤ p.1.2 := Nat.gcd_le_right _ (p.2.1.trans p.2.2)
      change Nat.gcd p.1.1 p.1.2 ≤ e 1 + 1
      omega
  have hvec : (∏ p ∈ sLat, MvPowerSeries.rayGeomSeries R (finsuppOfVec ![p.1.1, p.1.2])) =
      MvPowerSeries.vectorPartitionSeries R (fun u : sLat ↦ ![u.1.1.1, u.1.1.2]) := by
    rw [MvPowerSeries.vectorPartitionSeries_eq_prod_geom R (fun u h ↦
      Nat.not_lt_zero _ (u.1.2.1.trans_eq (by simpa [Pi.zero_apply] using congrFun h 0)))]
    exact (Finset.prod_coe_sort sLat fun u ↦
      MvPowerSeries.rayGeomSeries R (finsuppOfVec ![u.1.1, u.1.2])).symm
  rw [hprod_eq, hprod_G, hvec, MvPowerSeries.vectorPartitionSeries_coeff,
    upperBox_natCard_eq e sLat hsLat, coeff_upperVPV2DSeries]

end UpperVPVFormal

section UpperVPVAnalytic

/-- Norm summability of `y ^ a * z ^ b` over `UpperLat2D` for `‖y‖ < 1` and `‖z‖ < 1`. -/
theorem summable_upperLat2D_norm {𝕜 : Type*} [NormedField 𝕜] {y z : 𝕜}
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun p : UpperLat2D ↦ ‖y ^ p.1.1 * z ^ p.1.2‖) := by
  have hy_norm : ‖‖y‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg y)]
  have hz_norm : ‖‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
  have hprod : Summable (fun ab : ℕ × ℕ ↦ ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2) :=
    (summable_geometric_of_norm_lt_one hy_norm).mul_of_nonneg
      (summable_geometric_of_norm_lt_one hz_norm)
      (fun _ ↦ pow_nonneg (norm_nonneg y) _) (fun _ ↦ pow_nonneg (norm_nonneg z) _)
  refine (hprod.comp_injective Subtype.val_injective).congr fun p ↦ ?_
  simp [norm_mul, norm_pow]

/-- Multipliability of `(1 - y ^ a * z ^ b)⁻¹` over `UpperLat2D` for `‖y‖ < 1`, `‖z‖ < 1`. -/
theorem multipliable_inv_one_sub_upperLat2D {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {y z : 𝕜} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    Multipliable (fun p : UpperLat2D ↦ (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) := by
  have hs := summable_upperLat2D_norm hy hz
  have hev : ∀ᶠ p : UpperLat2D in Filter.cofinite, ‖y ^ p.1.1 * z ^ p.1.2‖ ≤ 1 / 2 :=
    (tendsto_order.mp hs.tendsto_cofinite_zero).2 (1 / 2) (by norm_num) |>.mono fun _ h ↦ h.le
  have hs_diff : Summable (fun p : UpperLat2D ↦ ‖(1 - y ^ p.1.1 * z ^ p.1.2)⁻¹ - 1‖) := by
    refine (hs.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [hev] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hlt1 : ‖y ^ p.1.1 * z ^ p.1.2‖ < 1 := by linarith
    have hne : 1 - y ^ p.1.1 * z ^ p.1.2 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
      rw [← h, norm_one] at hlt1; exact absurd hlt1 (lt_irrefl 1))
    have hsub : (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹ - 1 =
        (y ^ p.1.1 * z ^ p.1.2) / (1 - y ^ p.1.1 * z ^ p.1.2) := by
      field_simp [hne]; ring
    have hnorm : 1 / 2 ≤ ‖1 - y ^ p.1.1 * z ^ p.1.2‖ := by
      have htr := norm_sub_norm_le (1 : 𝕜) (y ^ p.1.1 * z ^ p.1.2)
      simp only [norm_one] at htr
      linarith
    rw [hsub, norm_div]
    calc ‖y ^ p.1.1 * z ^ p.1.2‖ / ‖1 - y ^ p.1.1 * z ^ p.1.2‖
        ≤ ‖y ^ p.1.1 * z ^ p.1.2‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hnorm
      _ = 2 * ‖y ^ p.1.1 * z ^ p.1.2‖ := by ring
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hs_diff

private noncomputable def upperCardLe (N : ℕ) (ab : ℕ × ℕ) : ℕ :=
  Nat.card (VectorPartition {v ∈ UpperCone2D | v 1 ≤ N} ![ab.1, ab.2])

private lemma upperCardLe_le (N : ℕ) (ab : ℕ × ℕ) :
    upperCardLe N ab ≤ Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) := by
  classical
  have _ : Finite (VectorPartition UpperCone2D ![ab.1, ab.2]) :=
    finite_vectorPartition zero_notMem_upperCone2D ![ab.1, ab.2]
  refine Nat.card_le_card_of_injective
    (fun q ↦ ⟨q.parts, fun {v} hv ↦ (q.parts_mem hv).1, q.parts_sum⟩) ?_
  intro q₁ q₂ h
  exact VectorPartition.ext
    (congrArg (fun x : VectorPartition UpperCone2D ![ab.1, ab.2] ↦ x.parts) h)

private lemma upperCardLe_eq_of_le {N : ℕ} {ab : ℕ × ℕ} (h : ab.2 ≤ N) :
    upperCardLe N ab = Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) := by
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨q.parts, fun {v} hv ↦ (q.parts_mem hv).1, q.parts_sum⟩
      invFun := fun q ↦ ⟨q.parts, fun {v} hv ↦ ⟨q.parts_mem hv, by
        have hle := (Multiset.le_sum_of_mem hv 1).trans_eq (congrFun q.parts_sum 1)
        exact hle.trans h⟩, q.parts_sum⟩
      left_inv := fun _ ↦ VectorPartition.ext rfl
      right_inv := fun _ ↦ VectorPartition.ext rfl }

private lemma vectorPartition_heq_of_parts_eq {S : Set (Fin 2 → ℕ)} {v₁ v₂ : Fin 2 → ℕ}
    (hv : v₁ = v₂) {q₁ : VectorPartition S v₁} {q₂ : VectorPartition S v₂}
    (hq : q₁.parts = q₂.parts) : q₁ ≍ q₂ := by
  subst hv
  exact heq_of_eq (VectorPartition.ext hq)

private def vectorPartition_insert_equiv {S : Set (Fin 2 → ℕ)}
    {v₀ : Fin 2 → ℕ} (hv₀ : v₀ ∉ S) (v : Fin 2 → ℕ) :
    VectorPartition (insert v₀ S) v ≃
      Σ k : {k : ℕ // ∀ i, k * v₀ i ≤ v i}, VectorPartition S (v - k.1 • v₀) where
  toFun q :=
    let k := q.parts.count v₀
    let p' := q.parts.filter (· ≠ v₀)
    have hsplit : Multiset.replicate k v₀ + p' = q.parts := by
      refine Multiset.ext.mpr fun x ↦ ?_
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hx : x = v₀
      · simp [k, hx]
      · simp [k, hx, Ne.symm hx]
    have hsum : k • v₀ + p'.sum = v := by
      rw [← Multiset.sum_replicate, ← Multiset.sum_add, hsplit, q.parts_sum]
    ⟨⟨k, fun i ↦ by
        have := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        omega⟩,
      ⟨p', fun {x} hx ↦ by
        have hx' := Multiset.mem_filter.mp hx
        exact (Set.mem_insert_iff.mp (q.parts_mem hx'.1)).resolve_left hx'.2,
        funext fun i ↦ by
          have := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢
          omega⟩⟩
  invFun x :=
    ⟨Multiset.replicate x.1.1 v₀ + x.2.parts, fun {u} hu ↦ by
      rcases Multiset.mem_add.mp hu with hu1 | hu2
      · rw [(Multiset.mem_replicate.mp hu1).2]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (x.2.parts_mem hu2),
      funext fun i ↦ by
        simp only [Multiset.sum_add, Multiset.sum_replicate, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, x.2.parts_sum, Pi.sub_apply]
        exact Nat.add_sub_cancel' (x.1.2 i)⟩
  left_inv q := VectorPartition.ext <| by
    dsimp only
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    by_cases hx : x = v₀
    · simp [hx]
    · simp [hx, Ne.symm hx]
  right_inv x := by
    dsimp only
    have hcount : (Multiset.replicate x.1.1 v₀ + x.2.parts).count v₀ = x.1.1 := by
      rw [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun h ↦ hv₀ (x.2.parts_mem h)), add_zero]
    have hfilt : (Multiset.replicate x.1.1 v₀ + x.2.parts).filter (· ≠ v₀) = x.2.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun u hu ↦
            not_not.mpr (Multiset.mem_replicate.mp hu).2),
        Multiset.filter_eq_self.mpr (fun u hu ↦
          show u ≠ v₀ from fun heq ↦ hv₀ (heq ▸ x.2.parts_mem hu)),
        zero_add]
    refine Sigma.ext (Subtype.ext hcount) ?_
    exact vectorPartition_heq_of_parts_eq (congrArg (fun k ↦ v - k • v₀) hcount) hfilt

private noncomputable def setOfFinsetLat (s : Finset UpperLat2D) : Set (Fin 2 → ℕ) :=
  {v | ∃ p ∈ s, v = ![p.1.1, p.1.2]}

private lemma zero_notMem_setOfFinsetLat (s : Finset UpperLat2D) :
    (0 : Fin 2 → ℕ) ∉ setOfFinsetLat s := by
  rintro ⟨p, _, hp⟩
  have h0 := congrFun hp 0
  simp only [Pi.zero_apply, Matrix.cons_val_zero] at h0
  exact Nat.not_lt_zero _ (p.2.1.trans_eq h0.symm)

private lemma finite_k_le_vec (v₀ : Fin 2 → ℕ) (hv₀ : 1 ≤ v₀ 0) (ab : ℕ × ℕ) :
    Finite {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i} :=
  Finite.of_injective (fun k : {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i} ↦
    (⟨k.1, Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_right k.1 hv₀).trans (k.2 0))⟩ : Fin (ab.1 + 1)))
    (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))

private lemma hasSum_finset_upperLat2D (s : Finset UpperLat2D) {y z : ℂ}
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun ab : ℕ × ℕ ↦
      (Nat.card (VectorPartition (setOfFinsetLat s) ![ab.1, ab.2]) : ℂ) *
        y ^ ab.1 * z ^ ab.2)
      (∏ p ∈ s, (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ∧
    Summable (fun ab : ℕ × ℕ ↦
      (Nat.card (VectorPartition (setOfFinsetLat s) ![ab.1, ab.2]) : ℝ) *
        ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : setOfFinsetLat ∅ = ∅ := by ext v; simp [setOfFinsetLat]
    rw [hempty, Finset.prod_empty]
    have hcard : ∀ ab : ℕ × ℕ, Nat.card (VectorPartition (∅ : Set (Fin 2 → ℕ)) ![ab.1, ab.2]) =
        if ab = (0, 0) then 1 else 0 := fun ab ↦ by
      split_ifs with hab
      · subst hab
        have huniq : Unique (VectorPartition (∅ : Set (Fin 2 → ℕ)) ![0, 0]) :=
          { default := ⟨0, fun hx ↦ False.elim (Multiset.notMem_zero _ hx),
              by ext i; fin_cases i <;> rfl⟩
            uniq := fun q ↦ VectorPartition.ext <| Multiset.eq_zero_iff_forall_notMem.mpr
              fun v hv ↦ q.parts_mem hv }
        exact Nat.card_unique
      · have hem : IsEmpty (VectorPartition (∅ : Set (Fin 2 → ℕ)) ![ab.1, ab.2]) := ⟨fun q ↦ by
          have hp0 : q.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv ↦ q.parts_mem hv
          have hs := q.parts_sum
          rw [hp0, Multiset.sum_zero] at hs
          have h0 := congrFun hs 0; have h1 := congrFun hs 1
          simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          exact hab (Prod.ext h0.symm h1.symm)⟩
        exact Nat.card_of_isEmpty
    constructor
    · refine (hasSum_ite_eq (0, 0) (1 : ℂ)).congr_fun fun ab ↦ ?_
      rw [hcard ab]; split_ifs with hab <;> simp [hab]
    · refine (hasSum_ite_eq (0, 0) (1 : ℝ)).summable.congr fun ab ↦ ?_
      rw [hcard ab]; split_ifs with hab <;> simp [hab]
  | insert a s ha ih =>
    let v₀ : Fin 2 → ℕ := ![a.1.1, a.1.2]
    have hv₀_not : v₀ ∉ setOfFinsetLat s := by
      rintro ⟨p, hp, hpeq⟩
      apply ha
      have hpa : p = a := Subtype.ext <| Prod.ext
        (by simpa [v₀] using (congrFun hpeq 0).symm)
        (by simpa [v₀] using (congrFun hpeq 1).symm)
      exact hpa ▸ hp
    have hset : setOfFinsetLat (insert a s) = insert v₀ (setOfFinsetLat s) := by
      ext v; simp [setOfFinsetLat, Finset.mem_insert, eq_comm, v₀]
    have hlt1 : ‖y ^ a.1.1 * z ^ a.1.2‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖y‖ ^ a.1.1 * ‖z‖ ^ a.1.2
          ≤ 1 * ‖z‖ ^ a.1.2 := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (norm_nonneg y) hy.le) (pow_nonneg (norm_nonneg z) _)
        _ < 1 := by
            rw [one_mul]
            exact pow_lt_one₀ (norm_nonneg z) hz (by have := a.2.1; have := a.2.2; omega)
    have hgeom : HasSum (fun k : ℕ ↦ (y ^ a.1.1 * z ^ a.1.2) ^ k)
        ((1 - y ^ a.1.1 * z ^ a.1.2)⁻¹) := hasSum_geometric_of_norm_lt_one hlt1
    have hgeom_norm : Summable (fun k : ℕ ↦ ‖(y ^ a.1.1 * z ^ a.1.2) ^ k‖) :=
      hgeom.summable.norm
    have ih_norm : Summable (fun ab : ℕ × ℕ ↦
        ‖(Nat.card (VectorPartition (setOfFinsetLat s) ![ab.1, ab.2]) : ℂ) *
          y ^ ab.1 * z ^ ab.2‖) :=
      ih.2.congr fun ab ↦ by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    have hprod_norm : Summable (fun x : (ℕ × ℕ) × ℕ ↦
        ‖((Nat.card (VectorPartition (setOfFinsetLat s) ![x.1.1, x.1.2]) : ℂ) *
          y ^ x.1.1 * z ^ x.1.2) * (y ^ a.1.1 * z ^ a.1.2) ^ x.2‖) :=
      (ih_norm.mul_of_nonneg hgeom_norm
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun x ↦ (norm_mul _ _).symm
    have hmul := ih.1.mul hgeom hprod_norm.of_norm
    let f : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun p ↦ (p.1.1 + p.2 * a.1.1, p.1.2 + p.2 * a.1.2)
    let hequiv : ∀ ab : ℕ × ℕ, f ⁻¹' {ab} ≃ {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i} :=
      fun ab ↦
      { toFun := fun x ↦ ⟨x.1.2, fun i ↦ by
          have hx := x.2
          simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Prod.ext_iff] at hx
          fin_cases i <;> simp [v₀] <;> omega⟩
        invFun := fun k ↦ ⟨((ab.1 - k.1 * a.1.1, ab.2 - k.1 * a.1.2), k.1), by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Prod.ext_iff]
          have h0 : k.1 * a.1.1 ≤ ab.1 := by simpa [v₀] using k.2 0
          have h1 : k.1 * a.1.2 ≤ ab.2 := by simpa [v₀] using k.2 1
          exact ⟨Nat.sub_add_cancel h0, Nat.sub_add_cancel h1⟩⟩
        left_inv := fun ⟨⟨⟨u, v⟩, k⟩, hx⟩ ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Prod.ext_iff] at hx
          obtain ⟨h0, h1⟩ := hx
          simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
          exact ⟨by omega, by omega⟩
        right_inv := fun _ ↦ rfl }
    have hfin_k : ∀ ab : ℕ × ℕ, Finite {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i} :=
      fun ab ↦ finite_k_le_vec v₀ a.2.1 ab
    let instFinK : ∀ ab : ℕ × ℕ, Fintype {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i} :=
      fun ab ↦ @Fintype.ofFinite _ (hfin_k ab)
    let _ : ∀ ab : ℕ × ℕ, Fintype (f ⁻¹' {ab}) := fun ab ↦
      let _ := instFinK ab; Fintype.ofEquiv _ (hequiv ab).symm
    have hcard_eq : ∀ ab : ℕ × ℕ,
        Nat.card (VectorPartition (setOfFinsetLat (insert a s)) ![ab.1, ab.2]) =
          ∑ x : f ⁻¹' {ab},
            Nat.card (VectorPartition (setOfFinsetLat s) ![x.1.1.1, x.1.1.2]) := fun ab ↦ by
      have _ := instFinK ab
      have _ : ∀ k : {k : ℕ // ∀ i, k * v₀ i ≤ ![ab.1, ab.2] i},
          Finite (VectorPartition (setOfFinsetLat s) (![ab.1, ab.2] - k.1 • v₀)) := fun k ↦
        finite_vectorPartition (zero_notMem_setOfFinsetLat s) _
      rw [hset, Nat.card_congr (vectorPartition_insert_equiv hv₀_not ![ab.1, ab.2]), Nat.card_sigma]
      refine Fintype.sum_equiv (hequiv ab).symm _ _ fun k ↦ ?_
      congr 2; ext i; fin_cases i <;> simp [hequiv, v₀]
    have hc_fib : HasSum (fun ab : ℕ × ℕ ↦
        (Nat.card (VectorPartition (setOfFinsetLat (insert a s)) ![ab.1, ab.2]) : ℂ) *
          y ^ ab.1 * z ^ ab.2)
        ((∏ p ∈ s, (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) * (1 - y ^ a.1.1 * z ^ a.1.2)⁻¹) := by
      have hfib := hmul.tsum_fiberwise f
      refine hfib.congr_fun fun ab ↦ ?_
      rw [tsum_fintype, hcard_eq ab, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Prod.ext_iff] at hx
      rw [← hx.1, ← hx.2, pow_add, pow_add, pow_mul, pow_mul, mul_pow]
      ring
    have hr_norm : Summable (fun p : (ℕ × ℕ) × ℕ ↦
        (Nat.card (VectorPartition (setOfFinsetLat s) ![p.1.1, p.1.2]) : ℝ) *
          ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2 * (‖y‖ ^ a.1.1 * ‖z‖ ^ a.1.2) ^ p.2) := by
      have hlt_r : ‖(‖y‖ ^ a.1.1 * ‖z‖ ^ a.1.2 : ℝ)‖ < 1 := by
        simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) _)
          (pow_nonneg (norm_nonneg z) _)), norm_mul, norm_pow] using hlt1
      have hgeom_r : Summable (fun k : ℕ ↦ (‖y‖ ^ a.1.1 * ‖z‖ ^ a.1.2) ^ k) :=
        summable_geometric_of_norm_lt_one hlt_r
      exact (ih.2.mul_of_nonneg hgeom_r (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    have hr_fib : Summable (fun ab : ℕ × ℕ ↦
        (Nat.card (VectorPartition (setOfFinsetLat (insert a s)) ![ab.1, ab.2]) : ℝ) *
          ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2) := by
      have hfib := (hr_norm.hasSum.tsum_fiberwise f).summable
      refine hfib.congr fun ab ↦ ?_
      rw [tsum_fintype, hcard_eq ab, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Prod.ext_iff] at hx
      rw [← hx.1, ← hx.2, pow_add, pow_add, pow_mul, pow_mul, mul_pow]
      ring
    rw [Finset.prod_insert ha, mul_comm (1 - y ^ a.1.1 * z ^ a.1.2)⁻¹]
    exact ⟨hc_fib, hr_fib⟩

private def upperBoxFinset (N : ℕ) : Finset UpperLat2D :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≤ p.2).attach.image toUpperLat

private lemma mem_upperBoxFinset {N : ℕ} {p : UpperLat2D} :
    p ∈ upperBoxFinset N ↔ p.1.2 ≤ N := by
  dsimp only [upperBoxFinset]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, _, rfl⟩
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).2).2
  · intro hp
    have hmem : p.1 ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ q.1 ≤ q.2 := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨p.2.1, p.2.2.trans hp⟩, ⟨p.2.1.trans p.2.2, hp⟩⟩, p.2.2⟩
    exact ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma setOfFinsetLat_upperBoxFinset (N : ℕ) :
    setOfFinsetLat (upperBoxFinset N) = {v ∈ UpperCone2D | v 1 ≤ N} := by
  ext v
  simp only [setOfFinsetLat, Set.mem_ofPred_eq, mem_upperCone2D_iff, mem_upperBoxFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p.2.1, p.2.2⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hN⟩
    refine ⟨⟨(v 0, v 1), h1, h2⟩, hN, ?_⟩
    ext i; fin_cases i <;> rfl

private lemma upperCardLe_eq_setOfFinsetLat (N : ℕ) (ab : ℕ × ℕ) :
    Nat.card (VectorPartition (setOfFinsetLat (upperBoxFinset N)) ![ab.1, ab.2]) =
      upperCardLe N ab := by
  rw [setOfFinsetLat_upperBoxFinset]; rfl

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasProd_upperVPV2D_complex_aux {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    HasProd (fun p : UpperLat2D ↦ (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹)
      (∑' ab : ℕ × ℕ, (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) *
        y ^ ab.1 * z ^ ab.2) ∧
    Summable (fun ab : ℕ × ℕ ↦
      (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℝ) * ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2) := by
  have hy_norm : ‖(‖y‖ : ℝ)‖ < 1 := by simpa using hy
  have hz_norm : ‖(‖z‖ : ℝ)‖ < 1 := by simpa using hz
  have hm_real : Multipliable (fun p : UpperLat2D ↦ (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹) :=
    multipliable_inv_one_sub_upperLat2D hy_norm hz_norm
  have hge1 : ∀ p : UpperLat2D, 1 ≤ (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹ := fun p ↦ by
    have hlt1 : ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2 < 1 := by
      calc ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2
          ≤ 1 * ‖z‖ ^ p.1.2 := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (norm_nonneg y) hy.le) (pow_nonneg (norm_nonneg z) _)
        _ < 1 := by
          rw [one_mul]; exact pow_lt_one₀ (norm_nonneg z) hz
            (by have := p.2.1; have := p.2.2; omega)
    have hpos : 0 < 1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2 := by linarith
    rw [one_le_inv₀ hpos]
    linarith [mul_nonneg (pow_nonneg (norm_nonneg y) p.1.1) (pow_nonneg (norm_nonneg z) p.1.2)]
  have hsum_real : Summable (fun ab : ℕ × ℕ ↦
      (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℝ) * ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2) := by
    refine summable_of_sum_le
      (c := ∏' p : UpperLat2D, (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹)
      (fun _ ↦ by positivity) fun F ↦ ?_
    let N := F.sup Prod.snd
    have hyC : ‖(‖y‖ : ℂ)‖ < 1 := by simpa using hy
    have hzC : ‖(‖z‖ : ℂ)‖ < 1 := by simpa using hz
    have hbox := (hasSum_finset_upperLat2D (upperBoxFinset N) hyC hzC).2
    simp only [upperCardLe_eq_setOfFinsetLat, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _)] at hbox
    calc ∑ ab ∈ F, (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℝ) *
            ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2
        = ∑ ab ∈ F, (upperCardLe N ab : ℝ) * ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2 :=
          Finset.sum_congr rfl fun ab hab ↦ by
            have hle : ab.2 ≤ N := Finset.le_sup (f := Prod.snd) hab
            rw [upperCardLe_eq_of_le hle]
      _ ≤ ∑' ab : ℕ × ℕ, (upperCardLe N ab : ℝ) * ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2 :=
          hbox.sum_le_tsum F fun _ _ ↦ by positivity
      _ = ∏ p ∈ upperBoxFinset N, (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹ := by
          have hC := (hasSum_finset_upperLat2D (upperBoxFinset N) hyC hzC).1
          have hC' : HasSum (fun ab : ℕ × ℕ ↦
              (((upperCardLe N ab : ℝ) * ‖y‖ ^ ab.1 * ‖z‖ ^ ab.2 : ℝ) : ℂ))
              (((∏ p ∈ upperBoxFinset N, (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹ : ℝ) : ℂ)) := by
            convert hC using 1
            · ext ab; rw [upperCardLe_eq_setOfFinsetLat]; push_cast; rfl
            · push_cast; rfl
          have hR := (hC'.map Complex.reCLM Complex.continuous_re).tsum_eq
          simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hR
      _ ≤ ∏' p : UpperLat2D, (1 - ‖y‖ ^ p.1.1 * ‖z‖ ^ p.1.2)⁻¹ :=
          ge_of_tendsto hm_real.hasProd <| Filter.eventually_atTop.mpr
            ⟨upperBoxFinset N, fun s hs ↦ by
              rw [← Finset.prod_sdiff hs]
              exact le_mul_of_one_le_left
                (Finset.prod_nonneg fun p _ ↦ zero_le_one.trans (hge1 p))
                (real_one_le_prod _ _ fun p _ ↦ hge1 p)⟩
  have hm := multipliable_inv_one_sub_upperLat2D hy hz
  have htend_prod : Filter.Tendsto
      (fun N : ℕ ↦ ∏ p ∈ upperBoxFinset N, (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹)
      Filter.atTop (nhds (∏' p : UpperLat2D, (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹)) := by
    refine hm.hasProd.comp ?_
    change Filter.Tendsto upperBoxFinset Filter.atTop Filter.atTop
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p ↦ p.1.2), fun N hN p hp ↦ mem_upperBoxFinset.mpr
      ((Finset.le_sup (f := fun p : UpperLat2D ↦ p.1.2) hp).trans hN)⟩
  have htend_sum : Filter.Tendsto
      (fun N : ℕ ↦ ∑' ab : ℕ × ℕ, (upperCardLe N ab : ℂ) * y ^ ab.1 * z ^ ab.2)
      Filter.atTop (nhds (∑' ab : ℕ × ℕ,
        (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) * y ^ ab.1 * z ^ ab.2)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_real (fun ab ↦ ?_)
      (Filter.Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ab.2] with N hN
      rw [upperCardLe_eq_of_le hN]
    · intro N ab
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (upperCardLe_le N ab)) (pow_nonneg (norm_nonneg y) _))
        (pow_nonneg (norm_nonneg z) _)
  have hcongr_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∑' ab : ℕ × ℕ,
        (Nat.card (VectorPartition (setOfFinsetLat (upperBoxFinset N)) ![ab.1, ab.2]) : ℂ) *
          y ^ ab.1 * z ^ ab.2)
      Filter.atTop (nhds (∑' ab : ℕ × ℕ,
        (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) * y ^ ab.1 * z ^ ab.2)) :=
    htend_sum.congr fun N ↦ tsum_congr fun ab ↦ by rw [upperCardLe_eq_setOfFinsetLat]
  have hcongr_prod := hcongr_tend.congr fun N ↦
    (hasSum_finset_upperLat2D (upperBoxFinset N) hy hz).1.tsum_eq
  have heq := tendsto_nhds_unique htend_prod hcongr_prod
  exact ⟨heq ▸ hm.hasProd, hsum_real⟩

/-- Complex analytic Upper VPV infinite product (`\eqref{21.27i}`) over `UpperLat2D` for
`‖y‖ < 1` and `‖z‖ < 1`. -/
theorem tprod_upperVPV2D_complex {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : UpperLat2D, (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) =
      ∑' ab : ℕ × ℕ, (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) *
        y ^ ab.1 * z ^ ab.2 :=
  (hasProd_upperVPV2D_complex_aux hy hz).1.tprod_eq

/-- Grouped complex analytic Upper VPV infinite product over coprime rays `PrimUpper2D`
(`\eqref{21.27i}`) for `‖y‖ < 1` and `‖z‖ < 1`. -/
theorem tprod_upperVPV2D_prim_complex {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' d : PrimUpper2D, ∏' n : ℕ+, (1 - (y ^ d.1.1 * z ^ d.1.2) ^ (n : ℕ))⁻¹) =
      ∑' ab : ℕ × ℕ, (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) *
        y ^ ab.1 * z ^ ab.2 := by
  have hp := (upperLatEquivPrimProd.symm.hasProd_iff (f := fun p : UpperLat2D ↦
    (1 - y ^ p.1.1 * z ^ p.1.2)⁻¹)).mpr (hasProd_upperVPV2D_complex_aux hy hz).1
  have hp' : HasProd
      (fun q : PrimUpper2D × ℕ+ ↦ (1 - (y ^ q.1.1.1 * z ^ q.1.1.2) ^ (q.2 : ℕ))⁻¹)
      (∑' ab : ℕ × ℕ, (Nat.card (VectorPartition UpperCone2D ![ab.1, ab.2]) : ℂ) *
        y ^ ab.1 * z ^ ab.2) :=
    hp.congr_fun fun ⟨d, n⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [upperLatEquivPrimProd_symm_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm d.1.1,
        mul_comm d.1.2]
  have hrow : ∀ d : PrimUpper2D, HasProd
      (fun n : ℕ+ ↦ (1 - (y ^ d.1.1 * z ^ d.1.2) ^ (n : ℕ))⁻¹)
      (∏' n : ℕ+, (1 - (y ^ d.1.1 * z ^ d.1.2) ^ (n : ℕ))⁻¹) := fun d ↦ by
    have hlt : ‖y ^ d.1.1 * z ^ d.1.2‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖y‖ ^ d.1.1 * ‖z‖ ^ d.1.2
          ≤ 1 * ‖z‖ ^ d.1.2 := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (norm_nonneg y) hy.le) (pow_nonneg (norm_nonneg z) _)
        _ < 1 := by
          rw [one_mul]; exact pow_lt_one₀ (norm_nonneg z) hz
            (by have := d.2.1; have := d.2.2.1; omega)
    exact (hasProd_complex_inv_one_sub_pnat_partition hlt).multipliable.hasProd
  exact (hp'.prod_fiberwise hrow).tprod_eq

private lemma multiset_sum_coord_eq {m : Multiset (Fin 2 → ℕ)} (i : Fin 2) :
    (m.map (· i)).sum = m.sum i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma upperCone2D_diag_card (n : ℕ) :
    Nat.card (VectorPartition UpperCone2D ![n, n]) = Fintype.card n.Partition := by
  have hd : (![1, 1] : Fin 2 → ℕ) ≠ 0 := by decide
  rw [← natCard_rayVectorPartition hd n]
  have hvec : n • (![1, 1] : Fin 2 → ℕ) = ![n, n] := by ext i; fin_cases i <;> simp
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨q.parts, fun {v} hv ↦ ?_, q.parts_sum.trans hvec.symm⟩
      invFun := fun q ↦ ⟨q.parts, fun {v} hv ↦ ?_, q.parts_sum.trans hvec⟩
      left_inv := fun _ ↦ VectorPartition.ext rfl
      right_inv := fun _ ↦ VectorPartition.ext rfl }
  · have hmem := q.parts_mem hv
    have hsum_eq : (q.parts.map (· 0)).sum = (q.parts.map (· 1)).sum := by
      rw [multiset_sum_coord_eq 0, multiset_sum_coord_eq 1, congrFun q.parts_sum 0,
        congrFun q.parts_sum 1]
      simp
    have h0le1 : ∀ u ∈ q.parts, u 0 ≤ u 1 := fun u hu ↦ (q.parts_mem hu).2
    have hveq : v 0 = v 1 := by
      by_contra hne
      have hlt : v 0 < v 1 := Nat.lt_of_le_of_ne hmem.2 hne
      have hsum_lt : (q.parts.map (· 0)).sum < (q.parts.map (· 1)).sum := by
        rw [← Multiset.cons_erase hv, Multiset.map_cons, Multiset.map_cons,
          Multiset.sum_cons, Multiset.sum_cons]
        have hrest : (Multiset.map (· 0) (q.parts.erase v)).sum ≤
            (Multiset.map (· 1) (q.parts.erase v)).sum := by
          have h01 : ∀ u ∈ q.parts.erase v, u 0 ≤ u 1 :=
            fun u hu ↦ h0le1 u (Multiset.mem_of_mem_erase hu)
          generalize hm : q.parts.erase v = m at h01 ⊢
          clear hm
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have ha := h01 a (Multiset.mem_cons_self _ _)
            have hs := ih (fun u hu ↦ h01 u (Multiset.mem_cons_of_mem hu))
            omega
        omega
      exact hsum_lt.ne hsum_eq
    refine ⟨v 0, hmem.1, ?_⟩
    ext i; fin_cases i <;> simp [hveq]
  · obtain ⟨k, hk, rfl⟩ := q.parts_mem hv
    exact ⟨by simpa using hk, by simp⟩

private lemma upperCone2D_12 :
    Nat.card (VectorPartition UpperCone2D ![1, 2]) = 1 := by
  have huniq : Unique (VectorPartition UpperCone2D ![1, 2]) :=
    { default := ⟨{![1, 2]}, fun hv ↦ by
        rw [Multiset.mem_singleton.mp hv]; exact ⟨by decide, by decide⟩,
        by simp⟩
      uniq := fun q ↦ VectorPartition.ext <| by
        have hlen : (q.parts.map (· 0)).sum = 1 := by
          rw [multiset_sum_coord_eq 0, congrFun q.parts_sum 0]; rfl
        have hpos : ∀ a ∈ q.parts, 1 ≤ a 0 := fun a ha ↦ (q.parts_mem ha).1
        have hne : q.parts ≠ 0 := fun hz ↦ by simp [hz] at hlen
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha0 : a 0 = 1 := by
          have h1 := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (· 0) ha)
          have h2 := hpos a ha
          omega
        have herase : q.parts.erase a = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb ↦ by
          have hb0 := hpos b (Multiset.mem_of_mem_erase hb)
          rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons, ha0] at hlen
          have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (· 0) hb)
          omega
        have hsing : q.parts = {a} := by rw [← Multiset.cons_erase ha, herase]; simp
        have hsum1 : a 1 = 2 := by
          have h1 := congrFun q.parts_sum 1
          rw [hsing] at h1
          simpa using h1
        have haeq : a = ![1, 2] := by ext i; fin_cases i <;> simp [ha0, hsum1]
        rw [hsing, haeq] }
  exact Nat.card_unique

private lemma upperCone2D_23 :
    Nat.card (VectorPartition UpperCone2D ![2, 3]) = 2 := by
  let q₁ : VectorPartition UpperCone2D ![2, 3] :=
    ⟨{![2, 3]}, fun hv ↦ by rw [Multiset.mem_singleton.mp hv]; exact ⟨by decide, by decide⟩,
      by simp⟩
  let q₂ : VectorPartition UpperCone2D ![2, 3] :=
    ⟨{![1, 1], ![1, 2]}, fun hv ↦ by
      rcases Multiset.mem_cons.mp hv with rfl | h
      · exact ⟨by decide, by decide⟩
      · rw [Multiset.mem_singleton.mp h]; exact ⟨by decide, by decide⟩,
      by ext i; fin_cases i <;> simp⟩
  have heq : VectorPartition UpperCone2D ![2, 3] ≃ Bool :=
    { toFun := fun q ↦ Multiset.card q.parts == 1
      invFun := fun b ↦ if b then q₁ else q₂
      left_inv := fun q ↦ VectorPartition.ext <| by
        have hsum0 : (q.parts.map (· 0)).sum = 2 := by
          rw [multiset_sum_coord_eq 0, congrFun q.parts_sum 0]; rfl
        have hsum1 : (q.parts.map (· 1)).sum = 3 := by
          rw [multiset_sum_coord_eq 1, congrFun q.parts_sum 1]; rfl
        have hpos : ∀ a ∈ q.parts, 1 ≤ a 0 ∧ a 0 ≤ a 1 := fun a ha ↦ q.parts_mem ha
        have hcard_le : Multiset.card q.parts ≤ 2 := by
          have hle_sum : ∀ m : Multiset (Fin 2 → ℕ), (∀ a ∈ m, 1 ≤ a 0) →
              Multiset.card m ≤ (m.map (· 0)).sum := fun m hm ↦ by
            induction m using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
              have := hm a (Multiset.mem_cons_self _ _)
              have := ih (fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu))
              omega
          exact (hle_sum q.parts fun a ha ↦ (hpos a ha).1).trans_eq hsum0
        have hne : q.parts ≠ 0 := fun hz ↦ by simp [hz] at hsum0
        have hcard_pos : 0 < Multiset.card q.parts := Multiset.card_pos.mpr hne
        have hcases : Multiset.card q.parts = 1 ∨ Multiset.card q.parts = 2 := by omega
        rcases hcases with h1 | h2
        · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
          have ha0 : a 0 = 2 := by simpa [ha] using hsum0
          have ha1 : a 1 = 3 := by simpa [ha] using hsum1
          have haeq : a = ![2, 3] := by ext i; fin_cases i <;> simp [ha0, ha1]
          simp [q₁, ha, haeq]
        · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
          have ha := hpos a (by simp [hab])
          have hb := hpos b (by simp [hab])
          have hs0 : a 0 + b 0 = 2 := by simpa [hab] using hsum0
          have hs1 : a 1 + b 1 = 3 := by simpa [hab] using hsum1
          have h0_eq : a 0 = 1 ∧ b 0 = 1 := by omega
          have h1_cases : (a 1 = 1 ∧ b 1 = 2) ∨ (a 1 = 2 ∧ b 1 = 1) := by omega
          dsimp only
          have hfalse : (Multiset.card q.parts == 1) = false := by simp [h2]
          rw [hfalse]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases h1_cases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · have haeq : a = ![1, 1] := by ext i; fin_cases i <;> simp [h0_eq.1, ha1]
            have hbeq : b = ![1, 2] := by ext i; fin_cases i <;> simp [h0_eq.2, hb1]
            simp [q₂, hab, haeq, hbeq]
          · have haeq : a = ![1, 2] := by ext i; fin_cases i <;> simp [h0_eq.1, ha1]
            have hbeq : b = ![1, 1] := by ext i; fin_cases i <;> simp [h0_eq.2, hb1]
            rw [hab, haeq, hbeq]
            exact congrArg (fun m ↦ m) (Multiset.pair_comm ![1, 1] ![1, 2])
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Small coefficient witnesses for `upperVPV2DSeries`: `p_{(1|1)} = 1`, `p_{(1|2)} = 1`,
`p_{(2|2)} = 2`, `p_{(2|3)} = 2`, `p_{(3|3)} = 3`. -/
theorem upperVPV2D_small_values :
    Nat.card (VectorPartition UpperCone2D ![1, 1]) = 1 ∧
    Nat.card (VectorPartition UpperCone2D ![1, 2]) = 1 ∧
    Nat.card (VectorPartition UpperCone2D ![2, 2]) = 2 ∧
    Nat.card (VectorPartition UpperCone2D ![2, 3]) = 2 ∧
    Nat.card (VectorPartition UpperCone2D ![3, 3]) = 3 := by
  refine ⟨?_, upperCone2D_12, ?_, upperCone2D_23, ?_⟩
  · rw [upperCone2D_diag_card 1]; exact card_partition_lt_eight 1
  · rw [upperCone2D_diag_card 2]; exact card_partition_lt_eight 2
  · rw [upperCone2D_diag_card 3]; exact card_partition_lt_eight 3

end UpperVPVAnalytic

end UpperVPV

end Papers.arxiv_2309_16094
