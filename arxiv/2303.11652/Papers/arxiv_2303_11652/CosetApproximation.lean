module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652 (v1),
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.BlockSpace

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Haar-Coset Averaging and Strong Measurability in $p$-Adic Central Block Spaces

This module formalizes the finite-rank Haar-coset averaging operators $P_N$ on annuli
$A_N = B^N \setminus B^{-N}$ and proves strong norm approximation in
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ ($1 \le r < \infty$, $\alpha \ge 0$), yielding
Bochner `AEStronglyMeasurable` measurability of Banach-valued families
$\omega \mapsto F(\cdot, \omega) \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ from joint
measurability on $\mathbb{Q}_p \times \Omega$.

## Main declarations

* `Papers.arxiv_2303_11652.centralAnnulus`: annular compact open set
  $A_N = B^N \setminus B^{-N} \subseteq \mathbb{Q}_p^*$.
* `Papers.arxiv_2303_11652.cosetAvgOp`: Haar-coset averaging operator $P_N$ averaging over
  cosets of $B^{-N}$ inside $A_N$.
* `Papers.arxiv_2303_11652.memCentralBlock_cosetAvgOp`,
  `Papers.arxiv_2303_11652.eCentralBlockNorm_cosetAvgOp_le`,
  `Papers.arxiv_2303_11652.tendsto_cosetAvgOp_centralBlockSpace`:
  contractive bound $\|P_N u\|_{\mathfrak{B}_{r,\alpha}} \le \|u\|_{\mathfrak{B}_{r,\alpha}}$
  and strong norm convergence $\|P_N u - u\|_{\mathfrak{B}_{r,\alpha}} \to 0$.
* `Papers.arxiv_2303_11652.aestronglyMeasurable_ofFn_of_prod_aestronglyMeasurable`:
  Bochner `AEStronglyMeasurable` measurability into `CentralBlockSpace p r α` from joint
  measurability on $\mathbb{Q}_p \times \Omega$.

## Source correspondence

* `main.tex` (Section 2.1 Definition 2.1, lines 210--218;
  Section 2.3 Theorem 2.4, lines 307--326): finite-rank approximation supporting Theorem 2.4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma padicHaar_centralBall_ne_zero (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma padicHaar_centralBall_rpow_ne_top (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ ⊤ := by
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero p k h1
  · exact padicHaar_centralBall_ne_top p k h1

private lemma nat_zpow_eq_ofReal_rpow (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ (k : ℝ)) := by
  rw [Real.rpow_intCast]
  cases k with
  | ofNat n =>
      simp [ENNReal.ofReal_pow (prime_pos p).le]
  | negSucc n =>
      simp [ENNReal.ofReal_inv_of_pos (pow_pos (prime_pos p) _),
        ENNReal.ofReal_pow (prime_pos p).le]

private lemma integral_norm_eq_toReal_lintegral_enorm' {p : ℕ} [Fact p.Prime]
    {μ : Measure ℚ_[p]} {f : ℚ_[p] → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ x, ‖f x‖ ∂μ = (∫⁻ x, ‖f x‖ₑ ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hf.norm]
  congr 1
  exact lintegral_congr fun x ↦ ofReal_norm (f x)

private lemma memCentralBlock_toAEEqFun {p : ℕ} [Fact p.Prime] {r α : ℝ}
    (u : CentralBlockSpace p r α) :
    MemCentralBlock p r α u.toAEEqFun :=
  ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩

/-! ### Central Annuli and Haar-Coset Averaging Operators -/

section CosetAvg

variable (p : ℕ) [Fact p.Prime]

/-- Compact open annulus $A_N = B^N \setminus B^{-N} \subseteq \mathbb{Q}_p^*$. -/
noncomputable def centralAnnulus (N : ℕ) : Set ℚ_[p] :=
  centralBall p (N : ℤ) \ centralBall p (-(N : ℤ))

theorem isCompact_centralAnnulus (N : ℕ) : IsCompact (centralAnnulus p N) :=
  (isCompact_centralBall p (N : ℤ)).diff (isOpen_centralBall p (-(N : ℤ)))

theorem measurableSet_centralAnnulus (N : ℕ) : MeasurableSet (centralAnnulus p N) :=
  (isCompact_centralAnnulus p N).measurableSet

theorem centralAnnulus_subset_puncturedPadic (N : ℕ) :
    centralAnnulus p N ⊆ puncturedPadic p := by
  intro x hx
  rw [mem_puncturedPadic_iff]
  rintro rfl
  exact hx.2 (zero_mem_centralBall p (-(N : ℤ)))

theorem iUnion_centralAnnulus : (⋃ N : ℕ, centralAnnulus p N) = puncturedPadic p := by
  ext x
  simp only [mem_iUnion, centralAnnulus, Set.mem_sdiff, mem_puncturedPadic_iff]
  refine ⟨fun ⟨N, _, hx2⟩ h0 ↦ hx2 (h0 ▸ zero_mem_centralBall p (-(N : ℤ))), fun hx0 ↦ ?_⟩
  obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x))
  have hnot : x ∉ ⋂ k : ℤ, centralBall p k := by rw [iInter_centralBall]; simpa using hx0
  obtain ⟨k₂, hxk₂⟩ := by simpa only [mem_iInter, not_forall] using hnot
  set N : ℕ := max k₁.natAbs k₂.natAbs
  have hNk₂ : -(N : ℤ) ≤ k₂ := by
    have : -k₂ ≤ k₂.natAbs := by omega
    omega
  exact ⟨N, centralBall_mono p (Int.le_natAbs.trans (by omega)) hxk₁,
    fun hxm ↦ hxk₂ (centralBall_mono p hNk₂ hxm)⟩

/-- Haar-coset averaging operator $P_N$ on the annulus $A_N = B^N \setminus B^{-N}$:
averages $f$ over the $B^{-N}$-coset $x + B^{-N}$ for $x \in A_N$ and vanishes outside $A_N$. -/
noncomputable def cosetAvgOp (N : ℕ) (f : ℚ_[p] → ℂ) (x : ℚ_[p]) : ℂ := by
  classical
  exact if x ∈ centralAnnulus p N then
    (p : ℂ) ^ (N : ℤ) * ∫ z in padicBall p (-(N : ℤ)) x, f z ∂(padicHaar p)
  else 0

private lemma padicBall_eq_of_mem_padicBall {k : ℤ} {a x : ℚ_[p]}
    (hx : x ∈ padicBall p k a) :
    padicBall p k x = padicBall p k a := by
  ext z
  simp only [mem_padicBall_iff]
  refine ⟨fun hzx ↦ ?_, fun hza ↦ ?_⟩
  · have hsub : z - a = (z - x) + (x - a) := by abel
    rw [hsub]
    exact (padic_norm_add_le_max p _ _).trans (max_le hzx hx)
  · have hsub : z - x = (z - a) - (x - a) := by abel
    rw [hsub, sub_eq_add_neg]
    exact (padic_norm_add_le_max p _ _).trans (max_le hza (by rwa [norm_neg]))

private lemma exists_coset_partition_centralAnnulus (N : ℕ) :
    ∃ s : Finset ℚ_[p],
      (∀ a ∈ s, a ∈ centralAnnulus p N) ∧
      (∀ a ∈ s, padicBall p (-(N : ℤ)) a ⊆ centralAnnulus p N) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (padicBall p (-(N : ℤ)) a) (padicBall p (-(N : ℤ)) b)) ∧
      (centralAnnulus p N = ⋃ a ∈ s, padicBall p (-(N : ℤ)) a) := by
  classical
  let Lsub := TauCeti.valuationBallAddSubgroup ℚ_[p] (N : ℤ)
  have hmem_Lsub {u : ℚ_[p]} : u ∈ Lsub ↔ u ∈ centralBall p (-(N : ℤ)) := by
    rw [TauCeti.mem_valuationBallAddSubgroup_iff, centralBall_eq_valuationBall, neg_neg]
  let q : ℚ_[p] → ℚ_[p] ⧸ Lsub := QuotientAddGroup.mk
  have hdisc : DiscreteTopology (ℚ_[p] ⧸ Lsub) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' centralBall p (-(N : ℤ)) = {(0 : ℚ_[p] ⧸ Lsub)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr (hmem_Lsub.mpr hx),
        fun hy ↦ hy ▸ ⟨0, zero_mem_centralBall p (-(N : ℤ)), rfl⟩⟩
    rw [← himg]
    exact QuotientAddGroup.isOpenMap_coe _ (isOpen_centralBall p (-(N : ℤ)))
  have hfin_q : (q '' centralAnnulus p N).Finite :=
    ((isCompact_centralAnnulus p N).image continuous_quotient_mk').finite_of_discrete
  have hex_rep (c : ℚ_[p] ⧸ Lsub) :
      ∃ a : ℚ_[p], (c ∈ q '' centralAnnulus p N → a ∈ centralAnnulus p N ∧ q a = c) := by
    by_cases hc : c ∈ q '' centralAnnulus p N
    · rcases hc with ⟨a, ha, rfl⟩
      exact ⟨a, fun _ ↦ ⟨ha, rfl⟩⟩
    · exact ⟨0, fun h ↦ (hc h).elim⟩
  choose rep hrep using hex_rep
  let s : Finset ℚ_[p] := hfin_q.toFinset.image rep
  have hs_mem (a : ℚ_[p]) (ha : a ∈ s) : a ∈ centralAnnulus p N := by
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    exact (hrep c (hfin_q.mem_toFinset.mp hc)).1
  have hs_sub (a : ℚ_[p]) (ha : a ∈ s) : padicBall p (-(N : ℤ)) a ⊆ centralAnnulus p N := by
    intro x hx
    have haA := hs_mem a ha
    rw [padicBall_eq_vadd] at hx; rcases hx with ⟨u, hu, rfl⟩
    dsimp only; rw [vadd_eq_add]
    have huN : u ∈ centralBall p (N : ℤ) := centralBall_mono p (by omega) hu
    refine ⟨add_mem_centralBall p haA.1 huN, fun hxu ↦ haA.2 ?_⟩
    simpa using add_mem_centralBall p hxu (neg_mem_centralBall p hu)
  have hs_disj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Disjoint (padicBall p (-(N : ℤ)) a) (padicBall p (-(N : ℤ)) b) := by
    intro a ha b hb hab
    rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    have hqa := (hrep ca (hfin_q.mem_toFinset.mp hca)).2
    have hqb := (hrep cb (hfin_q.mem_toFinset.mp hcb)).2
    rw [padicBall_eq_vadd] at hxa hxb
    rcases hxa with ⟨ua, hua, rfl⟩; rcases hxb with ⟨ub, hub, heq⟩
    dsimp only at heq; rw [vadd_eq_add, vadd_eq_add] at heq
    have h1 : -rep ca + rep cb = ua - ub := by
      calc -rep ca + rep cb = (rep cb + ub) - rep ca - ub := by abel
        _ = (rep ca + ua) - rep ca - ub := by rw [heq]
        _ = ua - ub := by abel
    have hq_eq : q (rep ca) = q (rep cb) :=
      QuotientAddGroup.eq.mpr (h1 ▸ Lsub.sub_mem (hmem_Lsub.mpr hua) (hmem_Lsub.mpr hub))
    exact hab (congrArg rep (hqa.symm.trans (hq_eq.trans hqb)))
  refine ⟨s, hs_mem, hs_sub, hs_disj, ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ hs_sub a ha hxa⟩
  have hqx : q x ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨x, hx, rfl⟩
  have hrep_qx := (hrep (q x) (hfin_q.mem_toFinset.mp hqx)).2
  refine ⟨rep (q x), Finset.mem_image_of_mem rep hqx, ?_⟩
  rw [padicBall_eq_vadd, mem_vadd_set]
  refine ⟨-(rep (q x)) + x, hmem_Lsub.mp (QuotientAddGroup.eq.mp hrep_qx), ?_⟩
  rw [vadd_eq_add]; abel

private lemma cosetAvgOp_eq_finset_sum (N : ℕ) (f : ℚ_[p] → ℂ) :
    ∃ s : Finset ℚ_[p],
      (∀ a ∈ s, a ∈ centralAnnulus p N) ∧
      (∀ a ∈ s, padicBall p (-(N : ℤ)) a ⊆ centralAnnulus p N) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (padicBall p (-(N : ℤ)) a) (padicBall p (-(N : ℤ)) b)) ∧
      cosetAvgOp p N f =
        ∑ a ∈ s, (padicBall p (-(N : ℤ)) a).indicator
          (fun _ ↦ (p : ℂ) ^ (N : ℤ) * ∫ z in padicBall p (-(N : ℤ)) a, f z ∂(padicHaar p)) := by
  obtain ⟨s, hs_mem, hs_sub, hs_disj, hs_cov⟩ := exists_coset_partition_centralAnnulus p N
  refine ⟨s, hs_mem, hs_sub, hs_disj, ?_⟩
  ext x
  simp only [cosetAvgOp, Finset.sum_apply]
  by_cases hx : x ∈ centralAnnulus p N
  · simp only [hx, ↓reduceIte]
    have hx_cov : x ∈ ⋃ a ∈ s, padicBall p (-(N : ℤ)) a := hs_cov ▸ hx
    rw [mem_iUnion₂] at hx_cov
    rcases hx_cov with ⟨a, ha_s, hxa⟩
    rw [Finset.sum_eq_single a]
    · rw [Set.indicator_of_mem hxa, padicBall_eq_of_mem_padicBall p hxa]
    · intro b hb hba
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hs_disj a ha_s b hb hba.symm) hxa) _
    · exact fun hnot ↦ (hnot ha_s).elim
  · simp only [hx, ↓reduceIte]
    refine (Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem (fun hxa ↦ hx ?_) _).symm
    exact hs_sub a ha hxa

/-- `cosetAvgOp p N f` belongs to the Schwartz--Bruhat space $S(\mathbb{Q}_p)$. -/
theorem cosetAvgOp_mem_localSchwartz (N : ℕ) (f : ℚ_[p] → ℂ) :
    cosetAvgOp p N f ∈ TauCeti.localSchwartz ℚ_[p] := by
  obtain ⟨s, _, _, _, hsum⟩ := cosetAvgOp_eq_finset_sum p N f
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ ↦
    TauCeti.localSchwartz_indicator_isCompact_isOpen (isCompact_padicBall p (-(N : ℤ)) a)
      (isOpen_padicBall p (-(N : ℤ)) a) _

private lemma lintegral_finset_sum_indicator_const {s : Finset ℚ_[p]}
    {S : ℚ_[p] → Set ℚ_[p]} (hS : ∀ a ∈ s, MeasurableSet (S a)) (c : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x, ∑ a ∈ s, (S a).indicator (fun _ ↦ c a) x ∂(padicHaar p) =
      ∑ a ∈ s, c a * padicHaar p (S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      have hm1 : Measurable (fun x ↦ (S i).indicator (fun _ ↦ c i) x) :=
        measurable_const.indicator (hS i (Finset.mem_insert_self i t))
      rw [lintegral_add_left hm1, lintegral_indicator_const (hS i (Finset.mem_insert_self i t)),
        ih (fun a ha ↦ hS a (Finset.mem_insert_of_mem ha))]

/-- `cosetAvgOp p N` maps central $(r, \alpha)$-blocks to central $(r, \alpha)$-blocks. -/
theorem isCentralBlock_cosetAvgOp {r α : ℝ} (hr : 1 ≤ r) (N : ℕ)
    {b : ℚ_[p] → ℂ} (hb : IsCentralBlock p r α b) :
    IsCentralBlock p r α (cosetAvgOp p N b) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb_meas : AEStronglyMeasurable b (padicHaar p) := hb.1
  obtain ⟨_, n, hb_supp, hnorm⟩ := hb
  obtain ⟨s, _, hs_sub, hs_disj, hsum⟩ := cosetAvgOp_eq_finset_sum p N b
  refine ⟨(localSchwartz_continuous p (cosetAvgOp_mem_localSchwartz p N b)).aestronglyMeasurable,
    n, ?_, ?_⟩
  · intro x hx
    rw [Function.mem_support] at hx
    by_cases hxa : x ∈ centralAnnulus p N
    · simp only [cosetAvgOp, hxa, ↓reduceIte] at hx
      have hex_z : ∃ z ∈ padicBall p (-(N : ℤ)) x, b z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (by rw [setIntegral_eq_zero_of_forall_eq_zero hall, mul_zero])
      rcases hex_z with ⟨z, hz_ball, hbz⟩
      have hzn : ‖z‖ ≤ (p : ℝ) ^ n :=
        (mem_centralBall_iff p).mp (hb_supp (Function.mem_support.mpr hbz))
      have hxz_lt : ‖x - z‖ < ‖x‖ := by
        have hx_not_small : (p : ℝ) ^ (-(N : ℤ)) < ‖x‖ := by
          rw [← not_le, ← mem_centralBall_iff p]
          exact hxa.2
        rw [norm_sub_rev]
        exact ((mem_padicBall_iff p).mp hz_ball).trans_lt hx_not_small
      have hx_le_z : ‖x‖ ≤ ‖z‖ := by
        have h1 : ‖x‖ ≤ max ‖x - z‖ ‖z‖ := by
          simpa only [sub_add_cancel] using Padic.nonarchimedean (x - z) z
        rcases le_max_iff.mp h1 with hle | hle
        · exact (not_lt_of_ge hle hxz_lt).elim
        · exact hle
      exact (mem_centralBall_iff p).mpr (hx_le_z.trans hzn)
    · simp [cosetAvgOp, hxa] at hx
  · let c : ℚ_[p] → ℂ := fun a ↦
      (p : ℂ) ^ (N : ℤ) * ∫ z in padicBall p (-(N : ℤ)) a, b z ∂(padicHaar p)
    have hball_meas (a : ℚ_[p]) : MeasurableSet (padicBall p (-(N : ℤ)) a) :=
      measurableSet_padicBall p (-(N : ℤ)) a
    have heLp_eq :
        eLpNorm (cosetAvgOp p N b) (ENNReal.ofReal r) (padicHaar p) =
          (∑ a ∈ s, ‖c a‖ₑ ^ r * padicHaar p (padicBall p (-(N : ℤ)) a)) ^ (1 / r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top
        (localSchwartz_continuous p (cosetAvgOp_mem_localSchwartz p N b)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hr_pos.le]
      congr 1
      have hfn_eq : (fun x ↦ ‖cosetAvgOp p N b x‖ₑ ^ r) =
          fun x ↦ ∑ a ∈ s, (padicBall p (-(N : ℤ)) a).indicator (fun _ ↦ ‖c a‖ₑ ^ r) x := by
        ext x
        rw [hsum]
        simp only [Finset.sum_apply]
        by_cases hx_ex : ∃ a ∈ s, x ∈ padicBall p (-(N : ℤ)) a
        · rcases hx_ex with ⟨a, ha_s, hxa⟩
          have h1 : ∑ d ∈ s, (padicBall p (-(N : ℤ)) d).indicator (fun _ ↦ c d) x = c a := by
            rw [Finset.sum_eq_single a]
            · exact Set.indicator_of_mem hxa _
            · intro d hd hda
              exact Set.indicator_of_notMem
                (Set.disjoint_left.mp (hs_disj a ha_s d hd hda.symm) hxa) _
            · exact fun hnot ↦ (hnot ha_s).elim
          have h2 : ∑ d ∈ s, (padicBall p (-(N : ℤ)) d).indicator (fun _ ↦ ‖c d‖ₑ ^ r) x =
              ‖c a‖ₑ ^ r := by
            rw [Finset.sum_eq_single a]
            · exact Set.indicator_of_mem hxa _
            · intro d hd hda
              exact Set.indicator_of_notMem
                (Set.disjoint_left.mp (hs_disj a ha_s d hd hda.symm) hxa) _
            · exact fun hnot ↦ (hnot ha_s).elim
          dsimp only [c] at h1
          rw [h1, h2]
        · push Not at hx_ex
          have h1 : ∑ d ∈ s, (padicBall p (-(N : ℤ)) d).indicator (fun _ ↦ c d) x = 0 :=
            Finset.sum_eq_zero fun d hd ↦ Set.indicator_of_notMem (hx_ex d hd) _
          have h2 : ∑ d ∈ s, (padicBall p (-(N : ℤ)) d).indicator (fun _ ↦ ‖c d‖ₑ ^ r) x = 0 :=
            Finset.sum_eq_zero fun d hd ↦ Set.indicator_of_notMem (hx_ex d hd) _
          dsimp only [c] at h1
          rw [h1, h2, eNorm_zero, ENNReal.zero_rpow_of_pos hr_pos]
      rw [hfn_eq, lintegral_finset_sum_indicator_const p (fun a _ ↦ hball_meas a)]
    have hterm_le (a : ℚ_[p]) (_ : a ∈ s) :
        ‖c a‖ₑ ^ r * padicHaar p (padicBall p (-(N : ℤ)) a) ≤
          ∫⁻ z in padicBall p (-(N : ℤ)) a, ‖b z‖ₑ ^ r ∂(padicHaar p) := by
      let Ca := padicBall p (-(N : ℤ)) a
      have hCa_meas : padicHaar p Ca = (p : ℝ≥0∞) ^ (-(N : ℤ)) :=
        padicHaar_padicBall p (-(N : ℤ)) a
      have hca_norm : ‖c a‖ ≤ (p : ℝ) ^ (N : ℝ) *
          (eLpNorm b 1 ((padicHaar p).restrict Ca)).toReal := by
        dsimp only [c]
        rw [norm_mul, norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast (p : ℝ) (N : ℤ),
          Int.cast_natCast, eLpNorm_one_eq_lintegral_eNorm hb_meas.restrict]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (prime_pos p).le _)
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_norm_eq_toReal_lintegral_enorm' hb_meas.restrict)
      have heLp1_le : eLpNorm b 1 ((padicHaar p).restrict Ca) ≤
          eLpNorm b (ENNReal.ofReal r) ((padicHaar p).restrict Ca) *
            (padicHaar p Ca) ^ (1 - 1 / r) := by
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (padicHaar p).restrict Ca) hr1
          hb_meas.restrict
        rwa [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr_pos.le,
          Measure.restrict_apply_univ] at h
      have hb_fin : eLpNorm b (ENNReal.ofReal r) ((padicHaar p).restrict Ca) < ⊤ :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
          (hnorm.trans_lt (padicHaar_centralBall_rpow_ne_top p (-α) n).lt_top)
      have hCa_fin : padicHaar p Ca ≠ ⊤ := by
        rw [hCa_meas]; exact ENNReal.zpow_ne_top
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (ENNReal.natCast_ne_top p) _
      have hca_enorm : ‖c a‖ₑ ≤
          (p : ℝ≥0∞) ^ (N : ℤ) * eLpNorm b (ENNReal.ofReal r) ((padicHaar p).restrict Ca) *
            (padicHaar p Ca) ^ (1 - 1 / r) := by
        have h0 : ‖c a‖ₑ ≤ ENNReal.ofReal ((p : ℝ) ^ (N : ℝ)) *
            eLpNorm b 1 ((padicHaar p).restrict Ca) := by
          rw [← ofReal_norm]
          refine (ENNReal.ofReal_le_ofReal hca_norm).trans ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (prime_pos p).le _),
            ENNReal.ofReal_toReal (heLp1_le.trans_lt (ENNReal.mul_lt_top hb_fin
              (ENNReal.rpow_lt_top_of_nonneg (by
                have : 1 / r ≤ 1 := div_le_one_of_le₀ hr hr_pos.le
                linarith) hCa_fin))).ne]
        refine h0.trans ?_
        have hpN : ENNReal.ofReal ((p : ℝ) ^ (N : ℝ)) = (p : ℝ≥0∞) ^ (N : ℤ) := by
          rw [← ENNReal.ofReal_rpow_of_pos (prime_pos p), ENNReal.ofReal_natCast,
            ENNReal.rpow_natCast, zpow_natCast]
        rw [hpN, mul_assoc]
        exact mul_le_mul_of_nonneg_left heLp1_le zero_le
      have hmul_pow := ENNReal.rpow_le_rpow hca_enorm hr_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top hb_meas.restrict,
        ENNReal.toReal_ofReal hr_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne',
        ENNReal.rpow_one, ← ENNReal.rpow_mul] at hmul_pow
      calc ‖c a‖ₑ ^ r * padicHaar p Ca
        _ ≤ (((p : ℝ≥0∞) ^ (N : ℤ)) ^ r *
              (∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p)) *
              (padicHaar p Ca) ^ ((1 - 1 / r) * r)) * padicHaar p Ca :=
            mul_le_mul_of_nonneg_right hmul_pow zero_le
        _ = ((p : ℝ≥0∞) ^ (N : ℤ)) ^ r * (padicHaar p Ca) ^ r *
              (∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p)) := by
            have hexp : (1 - 1 / r) * r = r - 1 := by field_simp [hr_pos.ne']
            rw [hexp]
            have hCa0 : padicHaar p Ca ≠ 0 := by
              rw [hCa_meas]; exact (ENNReal.zpow_pos
                (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
                (ENNReal.natCast_ne_top p) _).ne'
            have h1 : (padicHaar p Ca) ^ (r - 1) * padicHaar p Ca = (padicHaar p Ca) ^ r := by
              calc (padicHaar p Ca) ^ (r - 1) * padicHaar p Ca
                _ = (padicHaar p Ca) ^ ((r - 1) + 1) := by
                    rw [ENNReal.rpow_add (r - 1) 1 hCa0 hCa_fin, ENNReal.rpow_one]
                _ = (padicHaar p Ca) ^ r := by rw [sub_add_cancel]
            calc (((p : ℝ≥0∞) ^ (N : ℤ)) ^ r *
                  (∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p)) *
                  (padicHaar p Ca) ^ (r - 1)) * padicHaar p Ca
              _ = ((p : ℝ≥0∞) ^ (N : ℤ)) ^ r *
                    ((padicHaar p Ca) ^ (r - 1) * padicHaar p Ca) *
                    (∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p)) := by ring
              _ = ((p : ℝ≥0∞) ^ (N : ℤ)) ^ r * (padicHaar p Ca) ^ r *
                    (∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p)) := by rw [h1]
        _ = ∫⁻ z in Ca, ‖b z‖ₑ ^ r ∂(padicHaar p) := by
            rw [hCa_meas, ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
              ← ENNReal.zpow_add (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
                (ENNReal.natCast_ne_top p), add_neg_cancel, zpow_zero, ENNReal.one_rpow, one_mul]
    rw [heLp_eq]
    have hsum_le : ∑ a ∈ s, ‖c a‖ₑ ^ r * padicHaar p (padicBall p (-(N : ℤ)) a) ≤
        ∫⁻ z, ‖b z‖ₑ ^ r ∂(padicHaar p) := by
      calc ∑ a ∈ s, ‖c a‖ₑ ^ r * padicHaar p (padicBall p (-(N : ℤ)) a)
        _ ≤ ∑ a ∈ s, ∫⁻ z in padicBall p (-(N : ℤ)) a, ‖b z‖ₑ ^ r ∂(padicHaar p) :=
            Finset.sum_le_sum hterm_le
        _ = ∫⁻ z in ⋃ a ∈ s, padicBall p (-(N : ℤ)) a, ‖b z‖ₑ ^ r ∂(padicHaar p) :=
            (lintegral_biUnion_finset hs_disj (fun a _ ↦ hball_meas a) _).symm
        _ ≤ ∫⁻ z, ‖b z‖ₑ ^ r ∂(padicHaar p) := setLIntegral_le_lintegral _ _
    have hpow := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hr_pos.le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top hb_meas,
      ENNReal.toReal_ofReal hr_pos.le] at hnorm
    exact hpow.trans hnorm

private lemma setIntegral_norm_ball_le_of_isCentralBlock {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    (N : ℕ) {y : ℚ_[p]} (hy : y ∈ centralAnnulus p N) {a : ℚ_[p] → ℂ}
    (ha : IsCentralBlock p r α a) :
    ∫ z in padicBall p (-(N : ℤ)) y, ‖a z‖ ∂(padicHaar p) ≤
      (p : ℝ) ^ ((N : ℝ) * (α + 1 / r - 1)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have h1 : ∫ z in padicBall p (-(N : ℤ)) y, ‖a z‖ ∂(padicHaar p) =
      (eLpNorm a 1 ((padicHaar p).restrict (padicBall p (-(N : ℤ)) y))).toReal := by
    rw [integral_norm_eq_toReal_lintegral_enorm' ha.1.restrict,
      eLpNorm_one_eq_lintegral_eNorm ha.1.restrict]
  rw [h1]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (padicHaar p).restrict (padicBall p (-(N : ℤ)) y)) hr1 ha.1.restrict
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr_pos.le,
    Measure.restrict_apply_univ] at h2
  have hsub_compl : padicBall p (-(N : ℤ)) y ⊆ (centralBall p (-(N : ℤ)))ᶜ := by
    obtain ⟨_, _, hs_sub, _, hcov⟩ := exists_coset_partition_centralAnnulus p N
    rcases mem_iUnion₂.mp (hcov ▸ hy) with ⟨d, hd, hyd⟩
    rw [padicBall_eq_of_mem_padicBall p hyd]
    exact (hs_sub d hd).trans (Set.sdiff_subset_compl _ _)
  have h3 := ha.eLpNorm_restrict_compl_centralBall_le p hα hsub_compl
  have hfin_ball : padicHaar p (padicBall p (-(N : ℤ)) y) ≠ ⊤ := by
    rw [padicHaar_padicBall]
    exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (ENNReal.natCast_ne_top p) _
  have hfin_c : (padicHaar p (centralBall p (-(N : ℤ)))) ^ (-α) ≠ ⊤ :=
    padicHaar_centralBall_rpow_ne_top p (-α) (-(N : ℤ))
  have htot : eLpNorm a 1 ((padicHaar p).restrict (padicBall p (-(N : ℤ)) y)) ≤
      (padicHaar p (centralBall p (-(N : ℤ)))) ^ (-α) *
        (padicHaar p (padicBall p (-(N : ℤ)) y)) ^ (1 - 1 / r) :=
    h2.trans (mul_le_mul_of_nonneg_right h3 zero_le)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_c
    (ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / r ≤ 1 := div_le_one_of_le₀ hr hr_pos.le
      linarith) hfin_ball)) htot).trans ?_
  have hball_eq : padicHaar p (padicBall p (-(N : ℤ)) y) = (p : ℝ≥0∞) ^ (-(N : ℤ)) :=
    padicHaar_padicBall p (-(N : ℤ)) y
  rw [padicHaar_centralBall, hball_eq]
  have hp0 : (0 : ℝ) < p := prime_pos p
  have hz : (p : ℝ≥0∞) ^ (-(N : ℤ)) = ENNReal.ofReal ((p : ℝ) ^ (-(N : ℝ))) := by
    rw [nat_zpow_eq_ofReal_rpow p (-(N : ℤ)), Int.cast_neg, Int.cast_natCast]
  rw [hz, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
    ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _), ← Real.rpow_add hp0,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hp0.le _)]
  refine le_of_eq ?_
  congr 1
  ring

/-- Contractive block-norm bound
$\|P_N f\|_{\mathfrak{B}_{r,\alpha}} \le \|f\|_{\mathfrak{B}_{r,\alpha}}$. -/
theorem eCentralBlockNorm_cosetAvgOp_le {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) (N : ℕ)
    (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (cosetAvgOp p N f) ≤ eCentralBlockNorm p r α f := by
  refine (le_mul_eCentralBlockNorm_of_forall_decomp p (r := r) (α := α)
    (A := eCentralBlockNorm p r α (cosetAvgOp p N f)) (f := f)
    one_ne_zero ENNReal.one_ne_top fun lam a hdec ↦ ?_).trans_eq (one_mul _)
  have hcoset_eq (y : ℚ_[p]) :
      cosetAvgOp p N f y = ∑' k : ℕ, lam k • cosetAvgOp p N (a k) y := by
    by_cases hy : y ∈ centralAnnulus p N
    · simp only [cosetAvgOp, hy, ↓reduceIte]
      have hCy_sub : padicBall p (-(N : ℤ)) y ⊆ centralAnnulus p N := by
        obtain ⟨_, _, hs'_sub, _, hcov⟩ := exists_coset_partition_centralAnnulus p N
        rcases mem_iUnion₂.mp (hcov ▸ hy) with ⟨d, hd, hyd⟩
        rw [padicBall_eq_of_mem_padicBall p hyd]
        exact hs'_sub d hd
      have hCy_fin : padicHaar p (padicBall p (-(N : ℤ)) y) < ⊤ := by
        rw [padicHaar_padicBall]
        exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
          (ENNReal.natCast_ne_top p) _
      have hae_Cy : (fun z ↦ ∑' k : ℕ, lam k • a k z) =ᵐ[(padicHaar p).restrict
          (padicBall p (-(N : ℤ)) y)] f :=
        (ae_restrict_of_ae hdec.2.2).mono fun _ hz ↦ hz.tsum_eq
      rw [← integral_congr_ae hae_Cy]
      let μCy := (padicHaar p).restrict (padicBall p (-(N : ℤ)) y)
      have : IsFiniteMeasure μCy := ⟨by rwa [Measure.restrict_apply_univ]⟩
      have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
      have ha_mem (k : ℕ) : MemLp (a k) (ENNReal.ofReal r) μCy :=
        (hdec.2.1 k).memCentralBlock p |>.memLp_compact_punctured p hr hα
          (isCompact_padicBall p (-(N : ℤ)) y)
          (hCy_sub.trans (centralAnnulus_subset_puncturedPadic p N))
      have ha_int (k : ℕ) : Integrable (a k) μCy :=
        (ha_mem k).integrable hr1
      have hint_term (k : ℕ) : Integrable (fun z ↦ lam k • a k z) μCy :=
        ((ha_mem k).const_smul (lam k)).integrable hr1
      let Bconst : ℝ := (p : ℝ) ^ ((N : ℝ) * (α + 1 / r - 1))
      have hBconst_pos : 0 < Bconst := Real.rpow_pos_of_pos (prime_pos p) _
      have htsum_ne_top : (∑' k : ℕ, ∫⁻ z, ‖lam k • a k z‖ₑ ∂μCy) ≠ ⊤ := by
        have hterm_enorm (k : ℕ) :
            ∫⁻ z, ‖lam k • a k z‖ₑ ∂μCy ≤
              ‖lam k‖ₑ * ENNReal.ofReal Bconst := by
          simp_rw [eNorm_smul]
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have h1 : ∫⁻ z, ‖a k z‖ₑ ∂μCy =
              ENNReal.ofReal (∫ z, ‖a k z‖ ∂μCy) := by
            rw [integral_norm_eq_toReal_lintegral_enorm' (ha_int k).1,
              ENNReal.ofReal_toReal (ha_int k).2.ne]
          rw [h1]
          exact ENNReal.ofReal_le_ofReal
            (setIntegral_norm_ball_le_of_isCentralBlock p hr hα N hy (hdec.2.1 k))
        have hsum_lam_top : (∑' k : ℕ, ‖lam k‖ₑ) < ⊤ := by
          have hne : (∑' k : ℕ, (‖lam k‖₊ : ℝ≥0∞)) ≠ ⊤ :=
            ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hdec.1)
          exact hne.lt_top
        have hsum_le : (∑' k : ℕ, ∫⁻ z, ‖lam k • a k z‖ₑ ∂μCy) ≤
            (∑' k : ℕ, ‖lam k‖ₑ) * ENNReal.ofReal Bconst := by
          rw [← ENNReal.tsum_mul_right]
          exact Summable.tsum_le_tsum hterm_enorm CompleteLattice.summable CompleteLattice.summable
        exact (hsum_le.trans_lt (ENNReal.mul_lt_top hsum_lam_top ENNReal.ofReal_lt_top)).ne
      rw [integral_tsum (fun k ↦ (hint_term k).aestronglyMeasurable) htsum_ne_top,
        ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [integral_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · simp only [cosetAvgOp, hy, ↓reduceIte, smul_zero, tsum_zero]
  rw [one_mul]
  refine eCentralBlockNorm_le_of_isCentralBlockDecomp p
    ⟨hdec.1, fun k ↦ isCentralBlock_cosetAvgOp p hr N (hdec.2.1 k),
      Eventually.of_forall fun y ↦ ?_⟩
  rw [hcoset_eq y]
  refine (Summable.of_norm ((hdec.1.mul_right ((p : ℝ) ^ (N : ℝ) *
    (p : ℝ) ^ ((N : ℝ) * (α + 1 / r - 1)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)).hasSum
  by_cases hy : y ∈ centralAnnulus p N
  · simp only [cosetAvgOp, hy, ↓reduceIte, norm_smul, norm_mul, norm_zpow, Complex.norm_natCast,
      ← Real.rpow_intCast (p : ℝ) (N : ℤ), Int.cast_natCast]
    calc ‖lam k‖ * ((p : ℝ) ^ (N : ℝ) *
          ‖∫ z in padicBall p (-(N : ℤ)) y, a k z ∂(padicHaar p)‖)
      _ ≤ ‖lam k‖ * ((p : ℝ) ^ (N : ℝ) *
            ∫ z in padicBall p (-(N : ℤ)) y, ‖a k z‖ ∂(padicHaar p)) := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ ≤ ‖lam k‖ * ((p : ℝ) ^ (N : ℝ) *
            (p : ℝ) ^ ((N : ℝ) * (α + 1 / r - 1))) := by
          gcongr
          exact setIntegral_norm_ball_le_of_isCentralBlock p hr hα N hy (hdec.2.1 k)
  · simp only [cosetAvgOp, hy, ↓reduceIte, smul_zero, norm_zero]
    positivity

/-- Membership of `cosetAvgOp p N f` in `MemCentralBlock p r α`. -/
theorem memCentralBlock_cosetAvgOp {r α : ℝ} (hr : 1 ≤ r) (_hα : 0 ≤ α) (N : ℕ)
    {f : ℚ_[p] → ℂ} (hf : MemCentralBlock p r α f) :
    MemCentralBlock p r α (cosetAvgOp p N f) :=
  ⟨(localSchwartz_continuous p (cosetAvgOp_mem_localSchwartz p N f)).aestronglyMeasurable,
    (eCentralBlockNorm_cosetAvgOp_le p hr _hα N f).trans_lt hf.2⟩

/-- Every Schwartz--Bruhat function $\varphi \in S(\mathbb{Q}_p)$ belongs to
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ for $1 \le r < \infty$ and $\alpha \ge 0$. -/
theorem memCentralBlock_of_localSchwartz {r α : ℝ} (hr : 1 ≤ r) (_hα : 0 ≤ α)
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    MemCentralBlock p r α φ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨K, hK⟩ := exists_support_subset_centralBall_of_mem_localSchwartz p hφ
  obtain ⟨M, hM⟩ := (TauCeti.mem_localSchwartz_iff.mp hφ).2.isCompact.exists_bound_of_continuousOn
    (localSchwartz_continuous p hφ).continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ (x : ℚ_[p]) : ‖φ x‖ ≤ M₀ := by
    by_cases hx : x ∈ tsupport φ
    · exact (hM x hx).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right M 0
  let c : ℝ := M₀ * (p : ℝ) ^ ((K : ℝ) * (α + 1 / r)) + 1
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hb : IsCentralBlock p r α ((c : ℂ)⁻¹ • φ) := by
    refine ⟨(localSchwartz_continuous p hφ).aestronglyMeasurable.const_smul _, K,
      fun x hx ↦ hK (by simpa [hc_ne] using hx), ?_⟩
    have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have heLp : eLpNorm ((c : ℂ)⁻¹ • φ) (ENNReal.ofReal r) (padicHaar p) ≤
        ENNReal.ofReal (c⁻¹ * M₀) * (padicHaar p (centralBall p K)) ^ (1 / r) := by
      have h1 : eLpNorm ((c : ℂ)⁻¹ • φ) (ENNReal.ofReal r) (padicHaar p) ≤
          eLpNorm ((centralBall p K).indicator (fun _ : ℚ_[p] ↦ c⁻¹ * M₀))
            (ENNReal.ofReal r) (padicHaar p) :=
        eLpNorm_mono_real ((localSchwartz_continuous p hφ).aestronglyMeasurable.const_smul _)
          fun x ↦ by
            by_cases hx : x ∈ centralBall p K
            · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg hc_pos.le, Set.indicator_of_mem hx]
              exact mul_le_mul_of_nonneg_left (hM₀ x) (inv_nonneg.mpr hc_pos.le)
            · have hφ0 : φ x = 0 := Function.notMem_support.mp fun hxs ↦ hx (hK hxs)
              simp [hx, hφ0]
      refine h1.trans ?_
      rw [eLpNorm_indicator_const (measurableSet_centralBall p K).nullMeasurableSet hr_ne0 hr_top,
        ENNReal.toReal_ofReal hr_pos.le, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) (le_max_right M 0))]
    refine heLp.trans ?_
    rw [padicHaar_centralBall]
    have hp0 : (0 : ℝ) < p := prime_pos p
    have hz (e : ℝ) : ((p : ℝ≥0∞) ^ K) ^ e = ENNReal.ofReal ((p : ℝ) ^ ((K : ℝ) * e)) := by
      rw [nat_zpow_eq_ofReal_rpow p K,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _), ← Real.rpow_mul hp0.le]
    rw [hz (1 / r), hz (-α), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (le_max_right M 0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_eq : (p : ℝ) ^ ((K : ℝ) * (1 / r)) =
        (p : ℝ) ^ ((K : ℝ) * (α + 1 / r)) * (p : ℝ) ^ ((K : ℝ) * (-α)) := by
      rw [← Real.rpow_add hp0]; congr 1; ring
    rw [hpow_eq, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) ?_
    change c⁻¹ * M₀ * (p : ℝ) ^ ((K : ℝ) * (α + 1 / r)) ≤ 1
    rw [mul_assoc, inv_mul_le_iff₀ hc_pos, mul_one]
    dsimp only [c]; linarith
  have hφ_eq : φ = (c : ℂ) • ((c : ℂ)⁻¹ • φ) := by ext x; simp [hc_ne]
  refine ⟨(localSchwartz_continuous p hφ).aestronglyMeasurable, ?_⟩
  rw [hφ_eq]
  exact (eCentralBlockNorm_smul_le p r α (c : ℂ) _).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (hb.memCentralBlock p).2)

private lemma tendsto_cosetAvgOp_localSchwartz {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    Tendsto (fun N : ℕ ↦ centralBlockNorm p r α (φ - cosetAvgOp p N φ)) atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨K, hK⟩ := exists_support_subset_centralBall_of_mem_localSchwartz p hφ
  obtain ⟨L, hL⟩ := exists_coset_const_of_mem_localSchwartz p hφ
  obtain ⟨M, hM⟩ := (TauCeti.mem_localSchwartz_iff.mp hφ).2.isCompact.exists_bound_of_continuousOn
    (localSchwartz_continuous p hφ).continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ (x : ℚ_[p]) : ‖φ x‖ ≤ M₀ := by
    by_cases hx : x ∈ tsupport φ
    · exact (hM x hx).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right M 0
  let N₀ : ℕ := max K.natAbs L.natAbs
  have hdiff_eq (N : ℕ) (hN : N₀ ≤ N) :
      φ - cosetAvgOp p N φ = (centralBall p (-(N : ℤ))).indicator φ := by
    ext x
    simp only [Pi.sub_apply]
    by_cases hx_in : x ∈ centralBall p (-(N : ℤ))
    · have hnotA : x ∉ centralAnnulus p N := fun hxA ↦ hxA.2 hx_in
      simp only [cosetAvgOp, hnotA, ↓reduceIte, sub_zero, Set.indicator_of_mem hx_in]
    · by_cases hxN : x ∈ centralBall p (N : ℤ)
      · have hxA : x ∈ centralAnnulus p N := ⟨hxN, hx_in⟩
        have hconst : ∀ z ∈ padicBall p (-(N : ℤ)) x, φ z = φ x := by
          intro z hz
          have hsub : z - x ∈ centralBall p L := by
            rw [mem_centralBall_iff]
            have hzx : ‖z - x‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := hz
            refine hzx.trans (zpow_le_zpow_right₀ (one_lt_prime_real p).le ?_)
            have : -L ≤ L.natAbs := by omega
            omega
          simpa [add_sub_cancel] using hL x (z - x) hsub
        have hint_eq : ∫ z in padicBall p (-(N : ℤ)) x, φ z ∂(padicHaar p) =
            (p : ℂ) ^ (-(N : ℤ)) * φ x := by
          rw [setIntegral_congr_fun (measurableSet_padicBall p (-(N : ℤ)) x) hconst,
            MeasureTheory.setIntegral_const, Complex.real_smul]
          congr 1
          rw [Measure.real, padicHaar_padicBall, nat_zpow_eq_ofReal_rpow p (-(N : ℤ)),
            ENNReal.toReal_ofReal (Real.rpow_nonneg (prime_pos p).le _),
            Real.rpow_intCast]
          simp
        simp only [cosetAvgOp, hxA, ↓reduceIte, hint_eq, Set.indicator_of_notMem hx_in]
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        rw [← mul_assoc, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, one_mul, sub_self]
      · have hnotA : x ∉ centralAnnulus p N := fun hxA ↦ hxN hxA.1
        have hφ0 : φ x = 0 := Function.notMem_support.mp fun hxs ↦ hxN <| by
          refine centralBall_mono p ?_ (hK hxs)
          have : K ≤ K.natAbs := Int.le_natAbs
          omega
        simp only [cosetAvgOp, hnotA, ↓reduceIte, hφ0, sub_zero, Set.indicator_of_notMem hx_in]
  have hbound (N : ℕ) (hN : N₀ ≤ N) :
      centralBlockNorm p r α (φ - cosetAvgOp p N φ) ≤
        M₀ * (p : ℝ) ^ (-(N : ℝ) * (α + 1 / r)) := by
    rw [hdiff_eq N hN, centralBlockNorm_def]
    let ind := (centralBall p (-(N : ℤ))).indicator φ
    have hind_meas : AEStronglyMeasurable ind (padicHaar p) :=
      (localSchwartz_continuous p hφ).aestronglyMeasurable.indicator
        (measurableSet_centralBall p (-(N : ℤ)))
    by_cases hM₀0 : M₀ = 0
    · have hind0 : ind = 0 := by
        ext x
        by_cases hx : x ∈ centralBall p (-(N : ℤ))
        · simp only [ind, Set.indicator_of_mem hx, Pi.zero_apply]
          have hle0 := hM₀ x; rw [hM₀0, norm_le_zero_iff] at hle0; exact hle0
        · simp [ind, hx]
      change (eCentralBlockNorm p r α ind).toReal ≤ _
      rw [hind0, eCentralBlockNorm_zero, ENNReal.toReal_zero]
      exact mul_nonneg (le_max_right M 0) (Real.rpow_nonneg (prime_pos p).le _)
    · have hM₀_pos : 0 < M₀ := lt_of_le_of_ne (le_max_right M 0) (Ne.symm hM₀0)
      let cN : ℝ := M₀ * (p : ℝ) ^ (-(N : ℝ) * (α + 1 / r))
      have hcN_pos : 0 < cN := mul_pos hM₀_pos (Real.rpow_pos_of_pos (prime_pos p) _)
      have hcN_ne : (cN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcN_pos.ne'
      have hbN : IsCentralBlock p r α ((cN : ℂ)⁻¹ • ind) := by
        refine ⟨hind_meas.const_smul _, -(N : ℤ), fun x hx ↦ ?_, ?_⟩
        · rw [Function.mem_support, Pi.smul_apply] at hx
          by_contra hxB
          exact hx (by simp [ind, hxB])
        · have h1 : eLpNorm ((cN : ℂ)⁻¹ • ind) (ENNReal.ofReal r) (padicHaar p) ≤
              eLpNorm ((centralBall p (-(N : ℤ))).indicator (fun _ : ℚ_[p] ↦ cN⁻¹ * M₀))
                (ENNReal.ofReal r) (padicHaar p) :=
            eLpNorm_mono_real (hind_meas.const_smul _) fun x ↦ by
              by_cases hx : x ∈ centralBall p (-(N : ℤ))
              · simp only [ind, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, norm_mul,
                  norm_inv, Complex.norm_real, Real.norm_of_nonneg hcN_pos.le]
                exact mul_le_mul_of_nonneg_left (hM₀ x) (inv_nonneg.mpr hcN_pos.le)
              · simp [ind, hx]
          refine h1.trans ?_
          rw [eLpNorm_indicator_const (measurableSet_centralBall p (-(N : ℤ))).nullMeasurableSet
              hr_ne0 hr_top, ENNReal.toReal_ofReal hr_pos.le, ← ofReal_norm,
            Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcN_pos.le) hM₀_pos.le),
            padicHaar_centralBall]
          have hp0 : (0 : ℝ) < p := prime_pos p
          have hz (e : ℝ) : ((p : ℝ≥0∞) ^ (-(N : ℤ))) ^ e =
              ENNReal.ofReal ((p : ℝ) ^ (-(N : ℝ) * e)) := by
            rw [nat_zpow_eq_ofReal_rpow p (-(N : ℤ)),
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
              ← Real.rpow_mul hp0.le, Int.cast_neg, Int.cast_natCast]
          rw [hz (1 / r), hz (-α), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hcN_pos.le)
            hM₀_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_eq : (p : ℝ) ^ (-(N : ℝ) * (1 / r)) =
              (p : ℝ) ^ (-(N : ℝ) * (α + 1 / r)) * (p : ℝ) ^ (-(N : ℝ) * (-α)) := by
            rw [← Real.rpow_add hp0]; congr 1; ring
          rw [hpow_eq, ← mul_assoc, mul_assoc cN⁻¹]
          change cN⁻¹ * cN * (p : ℝ) ^ (-(N : ℝ) * (-α)) ≤ (p : ℝ) ^ (-(N : ℝ) * (-α))
          rw [inv_mul_cancel₀ hcN_pos.ne', one_mul]
      have hind_eq : ind = (cN : ℂ) • ((cN : ℂ)⁻¹ • ind) := by ext x; simp [hcN_ne]
      have henorm : eCentralBlockNorm p r α ind ≤ ENNReal.ofReal cN := by
        rw [hind_eq]
        refine (eCentralBlockNorm_smul_le p r α (cN : ℂ) _).trans ?_
        have hcnorm : ‖(cN : ℂ)‖ₑ = ENNReal.ofReal cN := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcN_pos.le]
        rw [hcnorm]
        exact mul_le_of_le_one_right zero_le (eCentralBlockNorm_le_one_of_isCentralBlock p hbN)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
        (ENNReal.toReal_ofReal hcN_pos.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eventually_atTop.mpr ⟨N₀, hbound⟩)
  have hlim : Tendsto (fun N : ℕ ↦ (p : ℝ) ^ (-(N : ℝ) * (α + 1 / r))) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ (p : ℝ) ^ (-(N : ℝ) * (α + 1 / r))) =
        fun N : ℕ ↦ ((p : ℝ) ^ ((N : ℝ) * (α + 1 / r)))⁻¹ := by
      ext N
      rw [show -(N : ℝ) * (α + 1 / r) = -((N : ℝ) * (α + 1 / r)) by ring,
        Real.rpow_neg (prime_pos p).le]
    rw [heq]
    have hexp : Tendsto (fun N : ℕ ↦ (N : ℝ) * (α + 1 / r)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
    exact ((tendsto_rpow_atTop_of_base_gt_one (p : ℝ)
      (one_lt_prime_real p)).comp hexp).inv_tendsto_atTop
  simpa using hlim.const_mul M₀

/-- Density of Schwartz--Bruhat functions $S(\mathbb{Q}_p)$ in
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ for $1 \le r < \infty$ and $\alpha \ge 0$. -/
theorem exists_localSchwartz_approx_centralBlockSpace {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (u : CentralBlockSpace p r α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : ℚ_[p] → ℂ) (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]),
      ‖u - CentralBlockSpace.ofFn φ (memCentralBlock_of_localSchwartz p
        (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α) hφ)‖ < δ := by
  have hr : 1 ≤ r := Fact.out
  have hα : 0 ≤ α := Fact.out
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  obtain ⟨lam, a, hdec, htsum⟩ := exists_isCentralBlockDecomp_tsum_lt p (r := r) (α := α)
    (f := u.toAEEqFun) (ENNReal.lt_add_right u.mem.ne one_ne_zero)
  have htail : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖lam (k + M)‖) atTop (𝓝 0) := by
    have heq : (fun M : ℕ ↦ ∑' k : ℕ, ‖lam (k + M)‖) =
        fun M : ℕ ↦ (∑' b : ℕ, ‖lam b‖) - ∑ i ∈ Finset.range M, ‖lam i‖ := by
      ext M
      exact eq_sub_iff_add_eq'.mpr (Summable.sum_add_tsum_nat_add M hdec.1)
    rw [heq]
    have hsub : Tendsto (fun M : ℕ ↦ (∑' b : ℕ, ‖lam b‖) - ∑ i ∈ Finset.range M, ‖lam i‖)
        atTop (𝓝 ((∑' b : ℕ, ‖lam b‖) - ∑' i : ℕ, ‖lam i‖)) :=
      tendsto_const_nhds.sub hdec.1.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  obtain ⟨M, hM_lt⟩ := (htail.eventually (gt_mem_nhds (half_pos hδ))).exists
  have hblock_approx (k : ℕ) :
      ∃ (ψ : ℚ_[p] → ℂ) (hψ : ψ ∈ TauCeti.localSchwartz ℚ_[p]),
        ‖lam k‖ * centralBlockNorm p r α (a k - ψ) <
          (δ / 2) / ((M : ℝ) + 1) := by
    rcases hdec.2.1 k with ⟨ha_meas, n, ha_supp, ha_norm⟩
    have ha_memLp : MemLp (a k) (ENNReal.ofReal r) (padicHaar p) :=
      ha_norm.trans_lt (padicHaar_centralBall_rpow_ne_top p (-α) n).lt_top
    have hp0 : (0 : ℝ) < p := prime_pos p
    let Ck : ℝ := (‖lam k‖ + 1) * (p : ℝ) ^ ((n : ℝ) * α)
    have hCk_pos : 0 < Ck := by dsimp only [Ck]; positivity
    let η : ℝ := ((δ / 2) / ((M : ℝ) + 1)) / Ck
    have hη_pos : 0 < η := div_pos (div_pos (half_pos hδ) (by positivity)) hCk_pos
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr1⟩
    obtain ⟨g, hg_ball, ψ₀, hψ₀, rfl⟩ :=
      (Metric.dense_iff.mp (dense_localSchwartz_lp p (r := r)))
        (ha_memLp.toLp (a k)) η hη_pos
    let ψ : ℚ_[p] → ℂ := (centralBall p n).indicator ψ₀
    have hψ : ψ ∈ TauCeti.localSchwartz ℚ_[p] := by
      rw [TauCeti.mem_localSchwartz_iff]
      refine ⟨(IsLocallyConstant.iff_eventually_eq ψ).mpr fun x ↦ ?_,
        HasCompactSupport.of_support_subset_isCompact (isCompact_centralBall p n)
          (Set.support_indicator_subset (s := centralBall p n) (f := ψ₀))⟩
      by_cases hx : x ∈ centralBall p n
      · filter_upwards [(isOpen_centralBall p n).mem_nhds hx,
          (IsLocallyConstant.iff_eventually_eq ψ₀).mp (TauCeti.mem_localSchwartz_iff.mp hψ₀).1 x]
          with y hy hy0
        simp [ψ, hx, hy, hy0]
      · filter_upwards [(isClosed_centralBall p n).isOpen_compl.mem_nhds hx] with y hy
        simp [ψ, hx, Set.notMem_of_mem_compl hy]
    refine ⟨ψ, hψ, ?_⟩
    have hdiff_eq : a k - ψ = (centralBall p n).indicator (a k - ψ₀) := by
      ext x
      by_cases hx : x ∈ centralBall p n
      · simp [ψ, hx]
      · have ha0 : a k x = 0 := Function.notMem_support.mp fun hxs ↦ hx (ha_supp hxs)
        simp [ψ, hx, ha0]
    have hψ₀_memLp := (localSchwartz_continuous p hψ₀).memLp_of_hasCompactSupport
      (p := ENNReal.ofReal r) (μ := padicHaar p) (TauCeti.mem_localSchwartz_iff.mp hψ₀).2
    have heLp_diff : eLpNorm (a k - ψ) (ENNReal.ofReal r) (padicHaar p) ≤ ENNReal.ofReal η := by
      rw [hdiff_eq]
      refine (eLpNorm_indicator_le (f := a k - ψ₀)
        (measurableSet_centralBall p n).nullMeasurableSet).trans ?_
      have hed : edist (hψ₀_memLp.toLp ψ₀) (ha_memLp.toLp (a k)) ≤ ENNReal.ofReal η := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hg_ball).le
      rwa [Lp.edist_toLp_toLp, eLpNorm_sub_comm] at hed
    let c₀ : ℝ := η * (p : ℝ) ^ ((n : ℝ) * α)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hc₀_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
    have hb_diff : IsCentralBlock p r α ((c₀ : ℂ)⁻¹ • (a k - ψ)) := by
      refine ⟨(ha_meas.sub (localSchwartz_continuous p hψ).aestronglyMeasurable).const_smul _,
        n, fun x hx ↦ ?_, ?_⟩
      · rw [Function.mem_support, Pi.smul_apply, hdiff_eq] at hx
        by_contra hxB
        exact hx (by simp [hxB])
      · refine (eLpNorm_const_smul_le (c := (c₀ : ℂ)⁻¹)).trans ?_
        have hcnorm : ‖(c₀ : ℂ)⁻¹‖ₑ = ENNReal.ofReal c₀⁻¹ := by
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
        rw [hcnorm, padicHaar_centralBall]
        have hz (e : ℝ) : ((p : ℝ≥0∞) ^ n) ^ e = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * e)) := by
          rw [nat_zpow_eq_ofReal_rpow p n,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _), ← Real.rpow_mul hp0.le]
        rw [hz (-α)]
        refine (mul_le_mul_of_nonneg_left heLp_diff zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [c₀]
        rw [mul_inv, mul_comm η⁻¹ _, mul_assoc, inv_mul_cancel₀ hη_pos.ne', mul_one,
          ← Real.rpow_neg hp0.le, neg_mul_eq_mul_neg]
    have hdiff_eq_smul : a k - ψ = (c₀ : ℂ) • ((c₀ : ℂ)⁻¹ • (a k - ψ)) := by
      ext x; simp [hc₀_ne]
    have henorm_diff : eCentralBlockNorm p r α (a k - ψ) ≤ ENNReal.ofReal c₀ := by
      rw [hdiff_eq_smul]
      refine (eCentralBlockNorm_smul_le p r α (c₀ : ℂ) _).trans ?_
      have hcnorm : ‖(c₀ : ℂ)‖ₑ = ENNReal.ofReal c₀ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
      rw [hcnorm]
      exact mul_le_of_le_one_right zero_le
        (eCentralBlockNorm_le_one_of_isCentralBlock p hb_diff)
    have hnorm_diff : centralBlockNorm p r α (a k - ψ) ≤ c₀ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm_diff).trans_eq
        (ENNReal.toReal_ofReal hc₀_pos.le)
    calc ‖lam k‖ * centralBlockNorm p r α (a k - ψ)
      _ ≤ ‖lam k‖ * c₀ := mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
      _ < (‖lam k‖ + 1) * c₀ := mul_lt_mul_of_pos_right (lt_add_one _) hc₀_pos
      _ = Ck * η := by dsimp only [Ck, c₀]; ring
      _ = (δ / 2) / ((M : ℝ) + 1) := mul_div_cancel₀ _ hCk_pos.ne'
  choose ψ hψ hψ_lt using hblock_approx
  let Φ : ℚ_[p] → ℂ := ∑ k ∈ Finset.range M, lam k • ψ k
  have hΦ : Φ ∈ TauCeti.localSchwartz ℚ_[p] :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hψ k)
  let hΦ_mem : MemCentralBlock p r α Φ := memCentralBlock_of_localSchwartz p hr hα hΦ
  refine ⟨Φ, hΦ, ?_⟩
  let uM : CentralBlockSpace p r α :=
    ∑ k ∈ Finset.range M, lam k • CentralBlockSpace.ofFn (a k) ((hdec.2.1 k).memCentralBlock p)
  have hΦ_eq_sum : CentralBlockSpace.ofFn Φ hΦ_mem =
      ∑ k ∈ Finset.range M, lam k • CentralBlockSpace.ofFn (ψ k)
        (memCentralBlock_of_localSchwartz p hr hα (hψ k)) := by
    apply CentralBlockSpace.ext
    apply AEEqFun.ext
    have hcoe_sum : ((∑ k ∈ Finset.range M, lam k • CentralBlockSpace.ofFn (ψ k)
        (memCentralBlock_of_localSchwartz p hr hα (hψ k))).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p]
        ∑ k ∈ Finset.range M, fun x ↦ lam k • ψ k x := by
      induction Finset.range M using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty, CentralBlockSpace.toAEEqFun_zero]
          exact AEEqFun.coeFn_zero
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, CentralBlockSpace.toAEEqFun_add,
            CentralBlockSpace.toAEEqFun_smul]
          filter_upwards [AEEqFun.coeFn_add
              (lam i • (CentralBlockSpace.ofFn (ψ i)
                (memCentralBlock_of_localSchwartz p hr hα (hψ i))).toAEEqFun)
              (∑ k ∈ s, lam k • CentralBlockSpace.ofFn (ψ k)
                (memCentralBlock_of_localSchwartz p hr hα (hψ k))).toAEEqFun,
            AEEqFun.coeFn_smul (lam i) (CentralBlockSpace.ofFn (ψ i)
              (memCentralBlock_of_localSchwartz p hr hα (hψ i))).toAEEqFun,
            CentralBlockSpace.coeFn_ofFn (ψ i) _, ih] with x h1 h2 h3 h4
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply] at h1 h2 h4 ⊢
          rw [h1, h2, h3, h4]
    filter_upwards [CentralBlockSpace.coeFn_ofFn Φ hΦ_mem, hcoe_sum] with x h1 h2
    rw [h1, h2]
    simp [Φ, Finset.sum_apply]
  have hu_tail : ‖u - uM‖ ≤ ∑' k : ℕ, ‖lam (k + M)‖ := by
    rw [CentralBlockSpace.norm_def]
    have hae_tail : ((u - uM).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p]
        fun x ↦ ∑' k : ℕ, lam (k + M) • a (k + M) x := by
      have hcoe_uM : (uM.toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p]
          ∑ k ∈ Finset.range M, fun x ↦ lam k • a k x := by
        dsimp only [uM]
        induction Finset.range M using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty, CentralBlockSpace.toAEEqFun_zero]
            exact AEEqFun.coeFn_zero
        | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, CentralBlockSpace.toAEEqFun_add,
              CentralBlockSpace.toAEEqFun_smul]
            filter_upwards [AEEqFun.coeFn_add
                (lam i • (CentralBlockSpace.ofFn (a i) ((hdec.2.1 i).memCentralBlock p)).toAEEqFun)
                (∑ k ∈ s, lam k • CentralBlockSpace.ofFn (a k)
                  ((hdec.2.1 k).memCentralBlock p)).toAEEqFun,
              AEEqFun.coeFn_smul (lam i)
                (CentralBlockSpace.ofFn (a i) ((hdec.2.1 i).memCentralBlock p)).toAEEqFun,
              CentralBlockSpace.coeFn_ofFn (a i) _, ih] with x h1 h2 h3 h4
            simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply] at h1 h2 h4 ⊢
            rw [h1, h2, h3, h4]
      filter_upwards [AEEqFun.coeFn_sub u.toAEEqFun uM.toAEEqFun, hdec.2.2, hcoe_uM] with x h1 h2 h3
      rw [CentralBlockSpace.toAEEqFun_sub, h1, Pi.sub_apply, h3, Finset.sum_apply,
        ← h2.tsum_eq, ← Summable.sum_add_tsum_nat_add M h2.summable, add_sub_cancel_left]
    rw [eCentralBlockNorm_congr_ae p hae_tail]
    have hdecomp_tail : IsCentralBlockDecomp p r α (fun x ↦ ∑' k : ℕ, lam (k + M) • a (k + M) x)
        (fun k ↦ lam (k + M)) (fun k ↦ a (k + M)) :=
      ⟨(summable_nat_add_iff M).mpr hdec.1, fun k ↦ hdec.2.1 (k + M),
        hdec.2.2.mono fun _ hx ↦ ((summable_nat_add_iff M).mpr hx.summable).hasSum⟩
    have hnorm_tail := eCentralBlockNorm_le_of_isCentralBlockDecomp p hdecomp_tail
    have hsum_top : (∑' k : ℕ, ‖lam (k + M)‖ₑ) ≠ ⊤ := by
      have h1 : (∑' k : ℕ, ‖lam (k + M)‖ₑ) ≤ ∑' k : ℕ, ‖lam k‖ₑ :=
        Summable.tsum_le_tsum_of_inj (fun k ↦ k + M) (add_left_injective M)
          (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl) CompleteLattice.summable CompleteLattice.summable
      exact (h1.trans_lt (htsum.trans (ENNReal.add_lt_top.mpr ⟨u.mem, ENNReal.one_lt_top⟩))).ne
    calc (eCentralBlockNorm p r α (fun x ↦ ∑' k : ℕ, lam (k + M) • a (k + M) x)).toReal
      _ ≤ (∑' k : ℕ, ‖lam (k + M)‖ₑ).toReal := ENNReal.toReal_mono hsum_top hnorm_tail
      _ = ∑' k : ℕ, ‖lam (k + M)‖ := by
          rw [ENNReal.tsum_toReal_eq (fun _ ↦ eNorm_ne_top)]
          simp
  have huM_Phi : ‖uM - CentralBlockSpace.ofFn Φ hΦ_mem‖ < δ / 2 := by
    rw [hΦ_eq_sum]
    dsimp only [uM]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range M,
          (lam k • CentralBlockSpace.ofFn (a k) ((hdec.2.1 k).memCentralBlock p) -
            lam k • CentralBlockSpace.ofFn (ψ k)
              (memCentralBlock_of_localSchwartz p hr hα (hψ k)))‖
      _ ≤ ∑ k ∈ Finset.range M,
            ‖lam k • CentralBlockSpace.ofFn (a k) ((hdec.2.1 k).memCentralBlock p) -
              lam k • CentralBlockSpace.ofFn (ψ k)
                (memCentralBlock_of_localSchwartz p hr hα (hψ k))‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range M, ‖lam k‖ * centralBlockNorm p r α (a k - ψ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_sub, norm_smul, CentralBlockSpace.norm_def, centralBlockNorm_def]
          congr 1
          have hae_sub :
              ((CentralBlockSpace.ofFn (a k) ((hdec.2.1 k).memCentralBlock p) -
                CentralBlockSpace.ofFn (ψ k)
                  (memCentralBlock_of_localSchwartz p hr hα (hψ k))).toAEEqFun : ℚ_[p] → ℂ)
                =ᵐ[padicHaar p] a k - ψ k := by
            filter_upwards [AEEqFun.coeFn_sub
                (CentralBlockSpace.ofFn (a k) ((hdec.2.1 k).memCentralBlock p)).toAEEqFun
                (CentralBlockSpace.ofFn (ψ k)
                  (memCentralBlock_of_localSchwartz p hr hα (hψ k))).toAEEqFun,
              CentralBlockSpace.coeFn_ofFn (a k) _,
              CentralBlockSpace.coeFn_ofFn (ψ k) _] with x h1 h2 h3
            rw [CentralBlockSpace.toAEEqFun_sub, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
          rw [eCentralBlockNorm_congr_ae p hae_sub]
      _ ≤ ∑ k ∈ Finset.range M, (δ / 2) / ((M : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ ↦ (hψ_lt k).le
      _ = (M : ℝ) * ((δ / 2) / ((M : ℝ) + 1)) := by simp
      _ < δ / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [half_pos hδ]
  calc ‖u - CentralBlockSpace.ofFn Φ hΦ_mem‖
    _ = ‖(u - uM) + (uM - CentralBlockSpace.ofFn Φ hΦ_mem)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - uM‖ + ‖uM - CentralBlockSpace.ofFn Φ hΦ_mem‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hu_tail.trans_lt hM_lt) huM_Phi
    _ = δ := add_halves δ

/-- Strong norm convergence $\|P_N u - u\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} \to 0$ as
$N \to \infty$ for every $u \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$. -/
theorem tendsto_cosetAvgOp_centralBlockSpace {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (u : CentralBlockSpace p r α) :
    Tendsto (fun N : ℕ ↦ CentralBlockSpace.ofFn (cosetAvgOp p N u.toAEEqFun)
      (memCentralBlock_cosetAvgOp p (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α) N
        ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩)) atTop (𝓝 u) := by
  have hr : 1 ≤ r := Fact.out
  have hα : 0 ≤ α := Fact.out
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ, hφ_lt⟩ :=
    exists_localSchwartz_approx_centralBlockSpace p u (by linarith : 0 < ε / 3)
  let hφ_mem := memCentralBlock_of_localSchwartz p hr hα hφ
  let uφ := CentralBlockSpace.ofFn φ hφ_mem
  have hφ_tendsto := tendsto_cosetAvgOp_localSchwartz p hr hα hφ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tendsto (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  let PN_u := CentralBlockSpace.ofFn (cosetAvgOp p N u.toAEEqFun)
    (memCentralBlock_cosetAvgOp p hr hα N ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩)
  let PN_φ := CentralBlockSpace.ofFn (cosetAvgOp p N φ)
    (memCentralBlock_cosetAvgOp p hr hα N hφ_mem)
  have h1 : ‖PN_u - PN_φ‖ ≤ ‖u - uφ‖ := by
    rw [CentralBlockSpace.norm_def, CentralBlockSpace.norm_def]
    have hae1 : ((PN_u - PN_φ).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p]
        cosetAvgOp p N (u.toAEEqFun - φ) := by
      filter_upwards [AEEqFun.coeFn_sub PN_u.toAEEqFun PN_φ.toAEEqFun,
        CentralBlockSpace.coeFn_ofFn (cosetAvgOp p N u.toAEEqFun) _,
        CentralBlockSpace.coeFn_ofFn (cosetAvgOp p N φ) _] with x h1 h2 h3
      rw [CentralBlockSpace.toAEEqFun_sub, h1, Pi.sub_apply, h2, h3]
      by_cases hx : x ∈ centralAnnulus p N
      · simp only [cosetAvgOp, hx, ↓reduceIte, Pi.sub_apply]
        have hu_int : IntegrableOn u.toAEEqFun (padicBall p (-(N : ℤ)) x) (padicHaar p) := by
          have hsub : padicBall p (-(N : ℤ)) x ⊆ centralAnnulus p N := by
            obtain ⟨_, _, hs_sub, _, hcov⟩ := exists_coset_partition_centralAnnulus p N
            rcases mem_iUnion₂.mp (hcov ▸ hx) with ⟨d, hd, hxd⟩
            rw [padicBall_eq_of_mem_padicBall p hxd]
            exact hs_sub d hd
          have hfin : (padicHaar p).restrict (padicBall p (-(N : ℤ)) x) Set.univ < ⊤ := by
            rw [Measure.restrict_apply_univ, padicHaar_padicBall]
            exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
              (ENNReal.natCast_ne_top p) _
          have : IsFiniteMeasure ((padicHaar p).restrict (padicBall p (-(N : ℤ)) x)) := ⟨hfin⟩
          have hu_mem : MemCentralBlock p r α u.toAEEqFun :=
            ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩
          exact (hu_mem.memLp_compact_punctured p hr hα
            (isCompact_padicBall p (-(N : ℤ)) x)
            (hsub.trans (centralAnnulus_subset_puncturedPadic p N))).integrable
            (ENNReal.one_le_ofReal.mpr hr)
        have hφ_int : IntegrableOn φ (padicBall p (-(N : ℤ)) x) (padicHaar p) := by
          have hfin : (padicHaar p).restrict (padicBall p (-(N : ℤ)) x) Set.univ < ⊤ := by
            rw [Measure.restrict_apply_univ, padicHaar_padicBall]
            exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
              (ENNReal.natCast_ne_top p) _
          have : IsFiniteMeasure ((padicHaar p).restrict (padicBall p (-(N : ℤ)) x)) := ⟨hfin⟩
          exact (localSchwartz_continuous p hφ).continuousOn.integrableOn_compact
            (isCompact_padicBall p (-(N : ℤ)) x)
        rw [← mul_sub, ← integral_sub hu_int hφ_int]
      · simp [cosetAvgOp, hx]
    have hae2 : ((u - uφ).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] u.toAEEqFun - φ := by
      filter_upwards [AEEqFun.coeFn_sub u.toAEEqFun uφ.toAEEqFun,
        CentralBlockSpace.coeFn_ofFn φ hφ_mem] with x h1 h2
      rw [CentralBlockSpace.toAEEqFun_sub, h1, Pi.sub_apply, h2, Pi.sub_apply]
    change (eCentralBlockNorm p r α (PN_u - PN_φ).toAEEqFun).toReal ≤
      (eCentralBlockNorm p r α (u - uφ).toAEEqFun).toReal
    rw [eCentralBlockNorm_congr_ae p hae1]
    refine ENNReal.toReal_mono (u - uφ).mem.ne ?_
    rw [eCentralBlockNorm_congr_ae p hae2]
    exact eCentralBlockNorm_cosetAvgOp_le p hr hα N _
  have h2 : ‖PN_φ - uφ‖ < ε / 3 := by
    have hdist := hN₀ N hN
    rw [centralBlockNorm_def, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
    have hae : ((PN_φ - uφ).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] -(φ - cosetAvgOp p N φ) := by
      filter_upwards [AEEqFun.coeFn_sub PN_φ.toAEEqFun uφ.toAEEqFun,
        CentralBlockSpace.coeFn_ofFn (cosetAvgOp p N φ) _,
        CentralBlockSpace.coeFn_ofFn φ hφ_mem] with x h1 h2 h3
      rw [CentralBlockSpace.toAEEqFun_sub, h1, Pi.sub_apply, h2, h3, Pi.neg_apply, Pi.sub_apply]
      ring
    change (eCentralBlockNorm p r α (PN_φ - uφ).toAEEqFun).toReal < ε / 3
    rw [eCentralBlockNorm_congr_ae p hae, eCentralBlockNorm_neg]
    exact hdist
  have h3 : ‖uφ - u‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact hφ_lt
  calc ‖PN_u - u‖
    _ = ‖(PN_u - PN_φ) + (PN_φ - uφ) + (uφ - u)‖ := by congr 1; abel
    _ ≤ ‖(PN_u - PN_φ) + (PN_φ - uφ)‖ + ‖uφ - u‖ := norm_add_le _ _
    _ ≤ ‖PN_u - PN_φ‖ + ‖PN_φ - uφ‖ + ‖uφ - u‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Bochner `AEStronglyMeasurable` measurability of $\omega \mapsto F(\cdot, \omega) \in
\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ from joint `AEStronglyMeasurable` measurability on
$\mathbb{Q}_p \times \Omega$. -/
theorem aestronglyMeasurable_ofFn_of_prod_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    {F : ℚ_[p] → Ω → ℂ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((padicHaar p).prod μ))
    (hF_mem : ∀ᵐ ω ∂μ, MemCentralBlock p r α (fun x ↦ F x ω)) :
    AEStronglyMeasurable
      (by classical exact (fun ω ↦ if h : MemCentralBlock p r α (fun x ↦ F x ω) then
        CentralBlockSpace.ofFn (fun x ↦ F x ω) h else (0 : CentralBlockSpace p r α)) :
        Ω → CentralBlockSpace p r α) μ := by
  classical
  have hr : 1 ≤ r := Fact.out
  have hα : 0 ≤ α := Fact.out
  let Φ : Ω → CentralBlockSpace p r α := fun ω ↦
    if h : MemCentralBlock p r α (fun x ↦ F x ω) then
      CentralBlockSpace.ofFn (fun x ↦ F x ω) h else 0
  let ΦN (N : ℕ) (ω : Ω) : CentralBlockSpace p r α :=
    if h : MemCentralBlock p r α (fun x ↦ F x ω) then
      CentralBlockSpace.ofFn (cosetAvgOp p N (fun x ↦ F x ω))
        (memCentralBlock_cosetAvgOp p hr hα N h)
    else 0
  have hΦN_meas (N : ℕ) : AEStronglyMeasurable (ΦN N) μ := by
    let hex := exists_coset_partition_centralAnnulus p N
    let s : Finset ℚ_[p] := hex.choose
    have hs_sub := hex.choose_spec.2.1
    have hs_disj := hex.choose_spec.2.2.1
    have hsum_eq := hex.choose_spec.2.2.2
    let indBlock (a : ℚ_[p]) : CentralBlockSpace p r α :=
      CentralBlockSpace.ofFn ((padicBall p (-(N : ℤ)) a).indicator (fun _ ↦ (1 : ℂ)))
        (memCentralBlock_of_localSchwartz p hr hα
          (TauCeti.localSchwartz_indicator_isCompact_isOpen
            (isCompact_padicBall p (-(N : ℤ)) a) (isOpen_padicBall p (-(N : ℤ)) a) 1))
    let coeff (a : ℚ_[p]) (ω : Ω) : ℂ :=
      (p : ℂ) ^ (N : ℤ) * ∫ z in padicBall p (-(N : ℤ)) a, F z ω ∂(padicHaar p)
    have hcoeff_meas (a : ℚ_[p]) : AEStronglyMeasurable (coeff a) μ := by
      have h1 : AEStronglyMeasurable (Function.uncurry F)
          (((padicHaar p).restrict (padicBall p (-(N : ℤ)) a)).prod μ) :=
        hF_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      have h2 : AEStronglyMeasurable ((Function.uncurry F) ∘ Prod.swap)
          (μ.prod ((padicHaar p).restrict (padicBall p (-(N : ℤ)) a))) :=
        (h1.mono_measure Measure.prod_swap.symm.ge).comp_measurable measurable_swap
      exact h2.integral_prod_right'.const_mul _
    let ΨN (ω : Ω) : CentralBlockSpace p r α :=
      ∑ a ∈ s, coeff a ω • indBlock a
    have hΨN_meas : AEStronglyMeasurable ΨN μ :=
      Finset.aestronglyMeasurable_fun_sum s fun a _ ↦
        AEStronglyMeasurable.smul_const (𝕜 := ℂ) (hcoeff_meas a) (indBlock a)
    refine hΨN_meas.congr ?_
    filter_upwards [hF_mem] with ω hω
    dsimp only [ΦN, ΨN]
    simp only [hω, ↓reduceDIte]
    apply CentralBlockSpace.ext
    apply AEEqFun.ext
    have hcoe_s : ((∑ a ∈ s, coeff a ω • indBlock a).toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p]
        ∑ a ∈ s, fun x ↦
          coeff a ω • (padicBall p (-(N : ℤ)) a).indicator (fun _ ↦ (1 : ℂ)) x := by
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty, CentralBlockSpace.toAEEqFun_zero]
          exact AEEqFun.coeFn_zero
      | @insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, CentralBlockSpace.toAEEqFun_add,
            CentralBlockSpace.toAEEqFun_smul]
          filter_upwards [AEEqFun.coeFn_add (coeff i ω • (indBlock i).toAEEqFun)
              (∑ x ∈ t, coeff x ω • indBlock x).toAEEqFun,
            AEEqFun.coeFn_smul (coeff i ω) (indBlock i).toAEEqFun,
            CentralBlockSpace.coeFn_ofFn ((padicBall p (-(N : ℤ)) i).indicator (fun _ ↦ (1 : ℂ)))
              _, ih] with x h1 h2 h3 h4
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply] at h1 h2 h4 ⊢
          rw [h1, h2, h3, h4]
    filter_upwards [hcoe_s, CentralBlockSpace.coeFn_ofFn
      (cosetAvgOp p N (fun x ↦ F x ω)) _] with x h1 h2
    rw [h1, h2]
    simp only [Finset.sum_apply, cosetAvgOp, coeff]
    by_cases hx : x ∈ centralAnnulus p N
    · simp only [hx, ↓reduceIte]
      have hxcov : x ∈ ⋃ a ∈ s, padicBall p (-(N : ℤ)) a := hsum_eq ▸ hx
      rcases mem_iUnion₂.mp hxcov with ⟨a, ha_s, hxa⟩
      rw [Finset.sum_eq_single a]
      · simp [Set.indicator_of_mem hxa, padicBall_eq_of_mem_padicBall p hxa]
      · intro b hb hba
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hs_disj a ha_s b hb hba.symm) hxa)]
      · exact fun hnot ↦ (hnot ha_s).elim
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hnot : x ∉ padicBall p (-(N : ℤ)) a := fun hxa ↦ hx (hs_sub a ha hxa)
      simp [Set.indicator_of_notMem hnot]
  refine aestronglyMeasurable_of_tendsto_ae atTop hΦN_meas ?_
  filter_upwards [hF_mem] with ω hω
  dsimp only [ΦN, Φ]
  simp only [hω, ↓reduceDIte]
  have hae_eq :
      (fun N : ℕ ↦ CentralBlockSpace.ofFn (cosetAvgOp p N (fun x ↦ F x ω))
        (memCentralBlock_cosetAvgOp p hr hα N hω)) =
      fun N : ℕ ↦ CentralBlockSpace.ofFn (cosetAvgOp p N
        (CentralBlockSpace.ofFn (fun x ↦ F x ω) hω).toAEEqFun)
        (memCentralBlock_cosetAvgOp p hr hα N
          (memCentralBlock_toAEEqFun (CentralBlockSpace.ofFn (fun x ↦ F x ω) hω))) := by
    ext N
    filter_upwards [CentralBlockSpace.coeFn_ofFn (cosetAvgOp p N (fun x ↦ F x ω)) _,
      CentralBlockSpace.coeFn_ofFn (cosetAvgOp p N
        (CentralBlockSpace.ofFn (fun x ↦ F x ω) hω).toAEEqFun) _] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ centralAnnulus p N
    · simp only [cosetAvgOp, hx, ↓reduceIte]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae
        (CentralBlockSpace.coeFn_ofFn (fun x ↦ F x ω) hω).symm)
    · simp [cosetAvgOp, hx]
  exact (tendsto_cosetAvgOp_centralBlockSpace p
    (CentralBlockSpace.ofFn (fun x ↦ F x ω) hω)).congr fun N ↦ (congrFun hae_eq N).symm

end CosetAvg

end Papers.arxiv_2303_11652
