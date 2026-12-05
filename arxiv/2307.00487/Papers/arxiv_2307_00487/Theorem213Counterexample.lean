module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.OmegaSelection
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

import Papers.arxiv_2307_00487.BaireCharacterizations
import PaperLib.Topology.SelectionPrinciples.LuzinFamily
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Compactification.StoneCech

/-!
# Continuum-Hypothesis Counterexample to Literal Theorem 2.13 and Corollary 2.14

In `arXiv:2307.00487v1`, Theorem 2.13 (`\label{AG}`, lines 253--260) and Corollary 2.14
(`\label{BHO}`, lines 262--264) print the finite-power equivalence using the union selection
principle $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$, whereas the proof
requires the finite-subfamily selection principle `HasOmegaFinSelection IsThetaOpen`.

Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), this module constructs a pair
of Sierpiński sets $S_1, S_2 \subseteq (\mathbb{N} \to \mathrm{Bool})$ with respect to the
fair-coin product probability measure whose shifted disjoint union
$Y \subseteq (\mathbb{N} \to \mathrm{Bool})$ is Hurewicz while $Y^2$ admits a clopen subspace with a
dominating continuous image in $\mathbb{N} \to \mathbb{N}$ and hence fails
$U_{\mathrm{fin}}(\Omega, \mathcal{O})$. Lifting $Y$ along a perfect map from a dense extremally
disconnected subspace $E \subseteq \beta\mathbb{N}$ gives an extremally disconnected space $E$
that is $\theta$-Hurewicz (and therefore satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ in both canonical and sequential
formulations) while $E^2$ fails both formulations of
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$, refuting the literal printed
statements of Theorem 2.13 and Corollary 2.14 under `CH` using solely standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_00487.exists_extremallyDisconnected_thetaOmegaUFin_not_sq_of_ch` — formal
  counterexample under `Cardinal.ContinuumHypothesis` refuting the literal printed statements of
  Theorem 2.13 and Corollary 2.14.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`, Section 2, Theorem 2.13, lines 253--260, and Corollary 2.14, lines
  262--264).
-/

public section

namespace Papers.arxiv_2307_00487

open Filter MeasureTheory PaperLib.TopologicalSpace Set TopologicalSpace
open scoped Cardinal ENNReal Topology

section FairCoinMeasureAndCylinders

private def Q1 : Set (ℕ → Bool) := {x | {k : ℕ | x k = true}.Finite}
private def P1 : Set (ℕ → Bool) := Q1ᶜ

private lemma q1_nonempty : Q1.Nonempty :=
  ⟨fun _ ↦ false, by simp [Q1]⟩

private lemma q1_countable : Q1.Countable := by
  let f : Q1 → Finset ℕ := fun x ↦ (show {k : ℕ | x.1 k = true}.Finite from x.2).toFinset
  have hf : Function.Injective f := fun x y hxy ↦ by
    apply Subtype.ext
    funext k
    have hk := Finset.ext_iff.mp hxy k
    simp only [f, Set.Finite.mem_toFinset, mem_ofPred_eq] at hk
    cases hx : x.1 k <;> cases hy : y.1 k <;> simp_all
  have : Countable Q1 := hf.countable
  exact Set.countable_coe_iff.mp this

private def bxor (z x : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ xor (z k) (x k)

private lemma bxor_bxor (z x : ℕ → Bool) : bxor z (bxor z x) = x := by
  ext k
  simp only [bxor]
  cases z k <;> cases x k <;> rfl

private lemma bxor_cancel_right (a b c : ℕ → Bool) :
    bxor (bxor a b) (bxor b (bxor a c)) = c := by
  ext k
  simp only [bxor]
  cases a k <;> cases b k <;> cases c k <;> rfl

private noncomputable def coinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure coinMeasure :=
  ⟨by
    simp only [coinMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

private lemma coinMeasure_singleton (b : Bool) : coinMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [coinMeasure]

private lemma coinMeasure_map_xor (b : Bool) : coinMeasure.map (xor b) = coinMeasure := by
  have hm : Measurable (xor b) := measurable_of_countable (xor b)
  rw [coinMeasure, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm false, Measure.map_dirac' hm true]
  cases b
  · rfl
  · exact add_comm _ _

private noncomputable def coinProdMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ coinMeasure

private lemma coinProdMeasure_univ : coinProdMeasure univ = 1 := by
  have h0 := Measure.infinitePi_pi (fun _ : ℕ ↦ coinMeasure) (s := ∅)
    (t := fun _ ↦ (univ : Set Bool)) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  simpa only [Finset.coe_empty, empty_pi, Finset.prod_empty, coinProdMeasure] using h0

private lemma measurable_bxor (z : ℕ → Bool) : Measurable (bxor z) :=
  Measurable.of_eval fun k ↦ (measurable_of_countable (xor (z k))).comp (measurable_pi_apply k)

private lemma coinProdMeasure_map_bxor (z : ℕ → Bool) :
    coinProdMeasure.map (bxor z) = coinProdMeasure := by
  have hm : ∀ k : ℕ, Measurable (xor (z k)) := fun k ↦ measurable_of_countable _
  have h := Measure.infinitePi_map_pi (fun _ : ℕ ↦ coinMeasure) hm
  change Measure.map (bxor z) (Measure.infinitePi fun _ : ℕ ↦ coinMeasure) =
    Measure.infinitePi fun _ : ℕ ↦ coinMeasure
  rw [show (bxor z : (ℕ → Bool) → ℕ → Bool) = fun x k ↦ xor (z k) (x k) from rfl, h]
  congr 1
  ext1 k
  exact coinMeasure_map_xor (z k)

private lemma coinProdMeasure_image_bxor_eq_zero (z : ℕ → Bool) {A : Set (ℕ → Bool)}
    (hA : coinProdMeasure A = 0) : coinProdMeasure (bxor z '' A) = 0 := by
  obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA
  have hsub : bxor z '' A ⊆ bxor z ⁻¹' B := by
    rintro _ ⟨x, hx, rfl⟩
    change bxor z (bxor z x) ∈ B
    rw [bxor_bxor]
    exact hAB hx
  have hpre : coinProdMeasure (bxor z ⁻¹' B) = 0 := by
    rw [← Measure.map_apply (measurable_bxor z) hBm, coinProdMeasure_map_bxor z, hB0]
  exact measure_mono_null hsub hpre

private def finCyl (n : ℕ) (w : Fin n → Bool) : Set (ℕ → Bool) :=
  {x | ∀ k : Fin n, x k.1 = w k}

private lemma isOpen_finCyl (n : ℕ) (w : Fin n → Bool) : IsOpen (finCyl n w) := by
  have heq : finCyl n w = ⋂ k : Fin n, (fun x : ℕ → Bool ↦ x k.1) ⁻¹' {w k} := by
    ext x
    simp [finCyl]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete {w k}).preimage (continuous_apply k.1)

private abbrev FinPat : Type :=
  (n : ℕ) × (Fin n → Bool)

private lemma eq_biUnion_finCyl_of_isOpen {W : Set (ℕ → Bool)} (hW : IsOpen W) :
    W = ⋃ p ∈ {p : FinPat | finCyl p.1 p.2 ⊆ W}, finCyl p.1 p.2 := by
  refine Subset.antisymm (fun x hxW ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hW x hxW
  let n : ℕ := I.sup id + 1
  let w : Fin n → Bool := fun k ↦ x k.1
  have hsub : finCyl n w ⊆ W := fun y hy ↦ hIu fun a ha ↦ by
    have haI : a ∈ I := Finset.mem_coe.mp ha
    have han : a < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) haI)
    have hya : y a = x a := hy ⟨a, han⟩
    exact hya.symm ▸ (hu a haI).2
  exact mem_iUnion₂.mpr ⟨⟨n, w⟩, hsub, fun k ↦ rfl⟩

private lemma coinProdMeasure_singleton_eq_zero (x : ℕ → Bool) : coinProdMeasure {x} = 0 := by
  have hle : ∀ n : ℕ, coinProdMeasure {x} ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    have hsub : ({x} : Set (ℕ → Bool)) ⊆ Set.pi (Finset.range n) (fun k ↦ {x k}) := by
      rintro y rfl k _
      rfl
    have hpi : coinProdMeasure (Set.pi (Finset.range n) (fun k ↦ {x k})) =
        (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [coinProdMeasure, Measure.infinitePi_pi (fun _ : ℕ ↦ coinMeasure)
        (fun k _ ↦ MeasurableSet.singleton (x k))]
      simp [coinMeasure_singleton]
    exact (measure_mono hsub).trans_eq hpi
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_bot_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle))

private lemma coinProdMeasure_countable_eq_zero {S : Set (ℕ → Bool)} (hS : S.Countable) :
    coinProdMeasure S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨e, he⟩ := hS.exists_eq_range hSne
    have hsub : S ⊆ ⋃ n : ℕ, {e n} := fun x hx ↦ by
      obtain ⟨n, rfl⟩ := he ▸ hx
      exact mem_iUnion.mpr ⟨n, rfl⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun n ↦ coinProdMeasure_singleton_eq_zero (e n))

private lemma coinProdMeasure_q1 : coinProdMeasure Q1 = 0 :=
  coinProdMeasure_countable_eq_zero q1_countable

private def limSupDiff (U V : ℕ → Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  ⋂ r : ℕ, ⋃ k ≥ r, (U k \ V k)

end FairCoinMeasureAndCylinders

section CardinalityAndGappedSeq

private noncomputable def enumSet (s : Set ℕ) (hs : s.Infinite) : ℕ ↪o ℕ := by
  classical
  have : Infinite s := hs.to_subtype
  exact Nat.orderEmbeddingOfSet s

private lemma enumSet_range (s : Set ℕ) (hs : s.Infinite) : range (enumSet s hs) = s := by
  classical
  have : Infinite s := hs.to_subtype
  simpa only [enumSet] using Nat.orderEmbeddingOfSet_range s

private lemma enumSet_mem (s : Set ℕ) (hs : s.Infinite) (n : ℕ) : enumSet s hs n ∈ s := by
  have h : enumSet s hs n ∈ range (enumSet s hs) := mem_range_self n
  rwa [enumSet_range s hs] at h

private lemma enumSet_eq_of_agree {s t : Set ℕ} (hs : s.Infinite) (ht : t.Infinite) {M : ℕ}
    (hagree : ∀ k ≤ M, k ∈ s ↔ k ∈ t) :
    ∀ m, enumSet s hs m ≤ M → enumSet s hs m = enumSet t ht m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_t : enumSet s hs m ∈ t := (hagree _ hmM).mp (enumSet_mem s hs m)
      rw [← enumSet_range t ht] at ha_t
      obtain ⟨j, hj⟩ := ha_t
      have hjm : j < m := (enumSet t ht).lt_iff_lt.mp (hj.symm ▸ hlt)
      have hjM : enumSet s hs j ≤ M := le_trans ((enumSet s hs).monotone hjm.le) hmM
      exact hjm.ne ((enumSet s hs).injective ((ih j hjm hjM).trans hj))
    · have hbM : enumSet t ht m ≤ M := le_trans hgt.le hmM
      have hb_s : enumSet t ht m ∈ s := (hagree _ hbM).mpr (enumSet_mem t ht m)
      rw [← enumSet_range s hs] at hb_s
      obtain ⟨j, hj⟩ := hb_s
      have hjm : j < m := (enumSet s hs).lt_iff_lt.mp (hj.symm ▸ hgt)
      have hjM : enumSet s hs j ≤ M := le_trans ((enumSet s hs).monotone hjm.le) hmM
      exact hjm.ne ((enumSet t ht).injective ((ih j hjm hjM).symm.trans hj))

private lemma enumSet_range_strictMono {u : ℕ → ℕ} (hu : StrictMono u) :
    ∀ n, enumSet (range u) (infinite_range_of_injective hu.injective) n = u n := by
  have hs : (range u).Infinite := infinite_range_of_injective hu.injective
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨j, hj⟩ := enumSet_mem (range u) hs n
      have hjn : j < n := hu.lt_iff_lt.mp (hj.symm ▸ hlt)
      exact hjn.ne ((enumSet (range u) hs).injective ((ih j hjn).trans hj))
    · have hu_mem : u n ∈ range (enumSet (range u) hs) := by
        rw [enumSet_range]; exact mem_range_self n
      obtain ⟨j, hj⟩ := hu_mem
      have hjn : j < n := (enumSet (range u) hs).lt_iff_lt.mp (hj.symm ▸ hgt)
      exact hjn.ne (hu.injective ((ih j hjn).symm.trans hj))

private noncomputable def enumTrue (x : P1) : ℕ → ℕ :=
  enumSet {k : ℕ | x.1 k = true} x.2

private lemma continuous_enumTrue : Continuous enumTrue := by
  refine continuous_pi fun n ↦ continuous_discrete_rng.mpr fun m ↦
    isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hxm : enumTrue x n = m := hx
  let U : Set P1 :=
    ⋂ k ∈ Finset.range (enumTrue x n + 1),
      (fun y : P1 ↦ y.1 k) ⁻¹' {x.1 k}
  have hUo : IsOpen U := isOpen_biInter_finset fun k _ ↦
    (isOpen_discrete {x.1 k}).preimage ((continuous_apply k).comp continuous_subtype_val)
  have hxU : x ∈ U := by simp [U]
  refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ ?_
  have hagree : ∀ k ≤ enumTrue x n, k ∈ {k | x.1 k = true} ↔ k ∈ {k | y.1 k = true} := by
    intro k hk
    have hyk : y.1 k = x.1 k :=
      mem_iInter₂.mp hy k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simp [hyk]
  change enumTrue y n = m
  rw [← hxm]
  exact (enumSet_eq_of_agree x.2 y.2 hagree n le_rfl).symm

private def gappedSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 + 1
  | n + 1 => max (gappedSeq f n + 2) (f (n + 1))

private lemma gappedSeq_strictMono (f : ℕ → ℕ) : StrictMono (gappedSeq f) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (by omega : gappedSeq f n < gappedSeq f n + 2) (le_max_left _ _)

private lemma gappedSeq_ge (f : ℕ → ℕ) (n : ℕ) : f n ≤ gappedSeq f n := by
  cases n with
  | zero => exact Nat.le_succ (f 0)
  | succ n => exact le_max_right _ _

private lemma mk_firstUncountableOrdinal :
    #FirstUncountableOrdinal = (Cardinal.aleph 1 : Cardinal.{1}) := by
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]

private lemma exists_surj_firstUncountableOrdinal_of_le_aleph_one {α : Type} [Nonempty α]
    (hcard : #α ≤ Cardinal.aleph 1) :
    ∃ f : FirstUncountableOrdinal → α, Function.Surjective f := by
  have hle : #(ULift.{1} α) ≤ #FirstUncountableOrdinal := by
    rw [Cardinal.mk_uLift, mk_firstUncountableOrdinal]
    simpa only [Cardinal.lift_aleph, Ordinal.lift_one] using Cardinal.lift_le.{1, 0}.mpr hcard
  obtain ⟨e⟩ := (Cardinal.le_def (ULift.{1} α) FirstUncountableOrdinal).mp hle
  refine ⟨fun ξ ↦ (Function.invFun e ξ).down, fun a ↦ ⟨e (ULift.up a), ?_⟩⟩
  change (Function.invFun e (e (ULift.up a))).down = a
  rw [Function.leftInverse_invFun e.injective (ULift.up a)]

private lemma exists_null_limSupDiff_enum_and_seq_enum_of_ch (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (G : FirstUncountableOrdinal → Set (ℕ → Bool)) (d : FirstUncountableOrdinal → (ℕ → ℕ)),
      (∀ α, coinProdMeasure (G α) = 0) ∧
      (∀ U V : ℕ → Set (ℕ → Bool), (∀ k, IsOpen (U k) ∧ IsOpen (V k)) →
        coinProdMeasure (limSupDiff U V) = 0 → ∃ α, G α = limSupDiff U V) ∧
      Function.Surjective d := by
  let OpenSet := {W : Set (ℕ → Bool) // IsOpen W}
  let basisOf : OpenSet → Set FinPat := fun W ↦ {p : FinPat | finCyl p.1 p.2 ⊆ W.1}
  have hbasis_inj : Function.Injective basisOf := fun W₁ W₂ h ↦ Subtype.ext <| by
    rw [eq_biUnion_finCyl_of_isOpen W₁.2, eq_biUnion_finCyl_of_isOpen W₂.2]
    change ⋃ p ∈ basisOf W₁, finCyl p.1 p.2 = ⋃ p ∈ basisOf W₂, finCyl p.1 p.2
    rw [h]
  have hFinPat_card : #FinPat ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have hOpen_card : #OpenSet ≤ Cardinal.continuum.{0} := by
    calc
      #OpenSet ≤ #(Set FinPat) := Cardinal.mk_le_of_injective hbasis_inj
      _ = 2 ^ #FinPat := Cardinal.mk_set
      _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hFinPat_card
      _ = Cardinal.continuum.{0} := Cardinal.two_power_aleph0
  have hSeq_card : #(ℕ → OpenSet × OpenSet) ≤ Cardinal.continuum.{0} := by
    have hprod : #(OpenSet × OpenSet) ≤ Cardinal.continuum.{0} := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      calc
        #OpenSet * #OpenSet ≤ Cardinal.continuum.{0} * Cardinal.continuum.{0} :=
          mul_le_mul' hOpen_card hOpen_card
        _ = Cardinal.continuum.{0} :=
          Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    calc
      #(ℕ → OpenSet × OpenSet) = #(OpenSet × OpenSet) ^ (#ℕ) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ Cardinal.continuum.{0} ^ ℵ₀ := by
        rw [Cardinal.mk_nat]
        exact Cardinal.power_le_power_right hprod
      _ = Cardinal.continuum.{0} := Cardinal.continuum_power_aleph0
  let toLimSup : (ℕ → OpenSet × OpenSet) → Set (ℕ → Bool) := fun p ↦
    limSupDiff (fun k ↦ (p k).1.1) (fun k ↦ (p k).2.1)
  let Good := {p : ℕ → OpenSet × OpenSet // coinProdMeasure (toLimSup p) = 0}
  have hGood_ne : Nonempty Good := ⟨fun _ ↦ (⟨∅, isOpen_empty⟩, ⟨∅, isOpen_empty⟩), by
    have h0 : toLimSup (fun _ ↦ (⟨∅, isOpen_empty⟩, ⟨∅, isOpen_empty⟩)) = ∅ := by
      ext x; simp [toLimSup, limSupDiff]
    simp [h0]⟩
  have hGood_card : #Good ≤ Cardinal.aleph 1 := by
    refine (Cardinal.mk_subtype_le _).trans (hSeq_card.trans ?_)
    rw [Cardinal.continuumHypothesis_iff.mp hCH]
  obtain ⟨g₀, hg₀⟩ := exists_surj_firstUncountableOrdinal_of_le_aleph_one hGood_card
  have hd_card : #(ℕ → ℕ) ≤ Cardinal.aleph 1 := by
    have hmk : #(ℕ → ℕ) = Cardinal.continuum.{0} := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat,
        Cardinal.power_self_eq le_rfl, Cardinal.two_power_aleph0]
    rw [hmk, Cardinal.continuumHypothesis_iff.mp hCH]
  obtain ⟨d, hd⟩ := exists_surj_firstUncountableOrdinal_of_le_aleph_one hd_card
  refine ⟨fun α ↦ toLimSup (g₀ α).1, d, fun α ↦ (g₀ α).2, fun U V hUV hnull ↦ ?_, hd⟩
  let p : ℕ → OpenSet × OpenSet := fun k ↦ (⟨U k, (hUV k).1⟩, ⟨V k, (hUV k).2⟩)
  obtain ⟨α, hα⟩ := hg₀ ⟨p, hnull⟩
  exact ⟨α, congrArg (fun q : Good ↦ toLimSup q.1) hα⟩

end CardinalityAndGappedSeq

section SierpinskiPairAndHurewicz

private noncomputable def zSeq (d : FirstUncountableOrdinal → (ℕ → ℕ))
    (α : FirstUncountableOrdinal) : ℕ → Bool := by
  classical
  exact fun k ↦ decide (k ∈ range (gappedSeq (d α)))

private lemma zSeq_mem_p1 (d : FirstUncountableOrdinal → (ℕ → ℕ))
    (α : FirstUncountableOrdinal) : zSeq d α ∈ P1 := by
  classical
  have heq : {k : ℕ | zSeq d α k = true} = range (gappedSeq (d α)) := by
    ext k; simp [zSeq]
  change {k : ℕ | zSeq d α k = true}.Infinite
  rw [heq]
  exact infinite_range_of_injective (gappedSeq_strictMono (d α)).injective

private lemma enumTrue_zSeq (d : FirstUncountableOrdinal → (ℕ → ℕ))
    (α : FirstUncountableOrdinal) (n : ℕ) :
    enumTrue ⟨zSeq d α, zSeq_mem_p1 d α⟩ n = gappedSeq (d α) n := by
  classical
  have heq : {k : ℕ | zSeq d α k = true} = range (gappedSeq (d α)) := by
    ext k; simp [zSeq]
  have hagree : ∀ k ≤ enumTrue ⟨zSeq d α, zSeq_mem_p1 d α⟩ n,
      k ∈ {k | zSeq d α k = true} ↔ k ∈ range (gappedSeq (d α)) := fun k _ ↦ by
    rw [heq]
  have h1 := enumSet_eq_of_agree (zSeq_mem_p1 d α)
    (infinite_range_of_injective (gappedSeq_strictMono (d α)).injective) hagree n le_rfl
  exact h1.trans (enumSet_range_strictMono (gappedSeq_strictMono (d α)) n)

private noncomputable def forbiddenSet (G : FirstUncountableOrdinal → Set (ℕ → Bool))
    (d : FirstUncountableOrdinal → (ℕ → ℕ)) (α : FirstUncountableOrdinal)
    (rec : ∀ β < α, (ℕ → Bool) × (ℕ → Bool)) : Set (ℕ → Bool) :=
  (⋃ β : {β : FirstUncountableOrdinal // β < α}, G β.1) ∪
    (bxor (zSeq d α) '' ⋃ β : {β : FirstUncountableOrdinal // β < α}, G β.1) ∪
    (⋃ β : {β : FirstUncountableOrdinal // β < α}, bxor (rec β.1 β.2).2 '' Q1) ∪
    (⋃ β : {β : FirstUncountableOrdinal // β < α},
      bxor (bxor (zSeq d α) (rec β.1 β.2).1) '' Q1)

private lemma coinProdMeasure_forbiddenSet
    (G : FirstUncountableOrdinal → Set (ℕ → Bool)) (hG : ∀ α, coinProdMeasure (G α) = 0)
    (d : FirstUncountableOrdinal → (ℕ → ℕ)) (α : FirstUncountableOrdinal)
    (rec : ∀ β < α, (ℕ → Bool) × (ℕ → Bool)) :
    coinProdMeasure (forbiddenSet G d α rec) = 0 := by
  have hcnt : ({β : FirstUncountableOrdinal | β < α}).Countable :=
    countable_iff_bddAbove_firstUncountableOrdinal.mpr ⟨α, fun _ h ↦ h.le⟩
  have : Countable {β : FirstUncountableOrdinal // β < α} := hcnt.to_subtype
  have h1 : coinProdMeasure (⋃ β : {β : FirstUncountableOrdinal // β < α}, G β.1) = 0 :=
    measure_iUnion_null fun β ↦ hG β.1
  have h2 : coinProdMeasure
      (bxor (zSeq d α) '' ⋃ β : {β : FirstUncountableOrdinal // β < α}, G β.1) = 0 :=
    coinProdMeasure_image_bxor_eq_zero _ h1
  have h3 : coinProdMeasure
      (⋃ β : {β : FirstUncountableOrdinal // β < α}, bxor (rec β.1 β.2).2 '' Q1) = 0 :=
    measure_iUnion_null fun β ↦ coinProdMeasure_image_bxor_eq_zero _ coinProdMeasure_q1
  have h4 : coinProdMeasure (⋃ β : {β : FirstUncountableOrdinal // β < α},
      bxor (bxor (zSeq d α) (rec β.1 β.2).1) '' Q1) = 0 :=
    measure_iUnion_null fun β ↦ coinProdMeasure_image_bxor_eq_zero _ coinProdMeasure_q1
  exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4

private lemma compl_nonempty_of_measure_eq_zero {A : Set (ℕ → Bool)} (hA : coinProdMeasure A = 0) :
    Aᶜ.Nonempty := by
  by_contra hEmpty
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hEmpty
  rw [hEmpty, coinProdMeasure_univ] at hA
  exact one_ne_zero hA

private noncomputable def sierpinskiStep
    (G : FirstUncountableOrdinal → Set (ℕ → Bool)) (hG : ∀ α, coinProdMeasure (G α) = 0)
    (d : FirstUncountableOrdinal → (ℕ → ℕ)) (α : FirstUncountableOrdinal)
    (rec : ∀ β < α, (ℕ → Bool) × (ℕ → Bool)) : (ℕ → Bool) × (ℕ → Bool) :=
  let x := (compl_nonempty_of_measure_eq_zero (coinProdMeasure_forbiddenSet G hG d α rec)).some
  (x, bxor (zSeq d α) x)

private lemma exists_sierpinskiPair_of_ch (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (x y : FirstUncountableOrdinal → (ℕ → Bool)) (d : FirstUncountableOrdinal → (ℕ → ℕ)),
      Function.Surjective d ∧
      (∀ α β, ∃ hp : bxor (x α) (y β) ∈ P1,
        (α = β → ∀ n, d α n ≤ enumTrue ⟨bxor (x α) (y β), hp⟩ n)) ∧
      (∀ U V : ℕ → Set (ℕ → Bool), (∀ k, IsOpen (U k) ∧ IsOpen (V k)) →
        coinProdMeasure (limSupDiff U V) = 0 →
        (range x ∩ limSupDiff U V).Countable ∧ (range y ∩ limSupDiff U V).Countable) := by
  obtain ⟨G, d, hG_null, hG_surj, hd_surj⟩ := exists_null_limSupDiff_enum_and_seq_enum_of_ch hCH
  let pair : FirstUncountableOrdinal → (ℕ → Bool) × (ℕ → Bool) :=
    WellFoundedLT.fix (sierpinskiStep G hG_null d)
  let x : FirstUncountableOrdinal → (ℕ → Bool) := fun α ↦ (pair α).1
  let y : FirstUncountableOrdinal → (ℕ → Bool) := fun α ↦ (pair α).2
  have hx_not : ∀ α : FirstUncountableOrdinal,
      x α ∉ forbiddenSet G d α (fun β _ ↦ pair β) := fun α ↦ by
    have hfix : pair α = sierpinskiStep G hG_null d α (fun β _ ↦ pair β) :=
      WellFoundedLT.fix_eq (sierpinskiStep G hG_null d) α
    have hx_eq : x α =
        (compl_nonempty_of_measure_eq_zero
          (coinProdMeasure_forbiddenSet G hG_null d α (fun β _ ↦ pair β))).some := by
      simp only [x]
      rw [hfix]
      rfl
    rw [hx_eq]
    exact (compl_nonempty_of_measure_eq_zero
      (coinProdMeasure_forbiddenSet G hG_null d α (fun β _ ↦ pair β))).some_mem
  have hy_eq : ∀ α : FirstUncountableOrdinal, y α = bxor (zSeq d α) (x α) := fun α ↦ by
    have hfix : pair α = sierpinskiStep G hG_null d α (fun β _ ↦ pair β) :=
      WellFoundedLT.fix_eq (sierpinskiStep G hG_null d) α
    simp only [y, x]
    rw [hfix]
    rfl
  have hxy_same : ∀ α : FirstUncountableOrdinal, bxor (x α) (y α) = zSeq d α := fun α ↦ by
    rw [hy_eq α]
    ext k
    simp only [bxor]
    cases x α k <;> cases zSeq d α k <;> rfl
  have hP1 : ∀ α β, bxor (x α) (y β) ∈ P1 := fun α β ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · intro hQ1
      apply hx_not β
      refine Or.inr (mem_iUnion.mpr ⟨⟨α, hlt⟩, ⟨bxor (x α) (y β), hQ1, ?_⟩⟩)
      rw [hy_eq β, bxor_cancel_right]
    · rw [hxy_same α]
      exact zSeq_mem_p1 d α
    · intro hQ1
      apply hx_not α
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨β, hgt⟩, ⟨bxor (x α) (y β), hQ1, ?_⟩⟩))
      change bxor (y β) (bxor (x α) (y β)) = x α
      ext k
      simp only [bxor]
      cases x α k <;> cases y β k <;> rfl
  refine ⟨x, y, d, hd_surj, fun α β ↦ ⟨hP1 α β, ?_⟩, fun U V hUV hnull ↦ ?_⟩
  · rintro rfl n
    have heq : (⟨bxor (x α) (y α), hP1 α α⟩ : P1) = ⟨zSeq d α, zSeq_mem_p1 d α⟩ :=
      Subtype.ext (hxy_same α)
    rw [heq, enumTrue_zSeq]
    exact gappedSeq_ge (d α) n
  · obtain ⟨β₀, hβ₀⟩ := hG_surj U V hUV hnull
    have hcnt_sub : {α : FirstUncountableOrdinal | α ≤ β₀}.Countable :=
      countable_iff_bddAbove_firstUncountableOrdinal.mpr ⟨β₀, fun _ h ↦ h⟩
    refine ⟨(hcnt_sub.image x).mono ?_, (hcnt_sub.image y).mono ?_⟩
    · rintro _ ⟨⟨α, rfl⟩, hxN⟩
      refine ⟨α, ?_, rfl⟩
      by_contra hlt
      apply hx_not α
      refine Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨β₀, lt_of_not_ge hlt⟩, ?_⟩)))
      rwa [hβ₀]
    · rintro _ ⟨⟨α, rfl⟩, hyN⟩
      refine ⟨α, ?_, rfl⟩
      by_contra hlt
      apply hx_not α
      refine Or.inl (Or.inl (Or.inr
        ⟨y α, mem_iUnion.mpr ⟨⟨β₀, lt_of_not_ge hlt⟩, hβ₀ ▸ hyN⟩, ?_⟩))
      rw [hy_eq α, bxor_bxor]

private lemma isHurewiczSpace_of_countable_inter_limSupDiff {S : Set (ℕ → Bool)}
    (hS : ∀ U V : ℕ → Set (ℕ → Bool), (∀ k, IsOpen (U k) ∧ IsOpen (V k)) →
      coinProdMeasure (limSupDiff U V) = 0 → (S ∩ limSupDiff U V).Countable) :
    IsHurewiczSpace S := by
  classical
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, fun x ↦ False.elim x.2⟩
  have hcov : ∀ k : ℕ, ∃ (W : ℕ → Set (ℕ → Bool)) (A : ℕ → Set S),
      (∀ m, IsOpen (W m) ∧ A m ∈ 𝒜 k ∧ Subtype.val ⁻¹' W m = A m) ∧
      (S ⊆ ⋃ m, W m) := fun k ↦ by
    obtain ⟨𝒯, h𝒯cnt, h𝒯sub, h𝒯eq⟩ := isOpen_sUnion_countable (𝒜 k) (h𝒜 k).1
    have h𝒯cov : ⋃₀ 𝒯 = univ := h𝒯eq.trans (h𝒜 k).2
    have h𝒯ne : 𝒯.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      obtain ⟨p0, hp0⟩ := hSne
      have : (⟨p0, hp0⟩ : S) ∈ ⋃₀ 𝒯 := h𝒯cov.symm ▸ mem_univ _
      simp [hemp] at this
    have : Nonempty 𝒯 := h𝒯ne.to_subtype
    have : Countable 𝒯 := Set.countable_coe_iff.mpr h𝒯cnt
    obtain ⟨e, he⟩ := exists_surjective_nat 𝒯
    have hlift : ∀ m : ℕ, ∃ W : Set (ℕ → Bool), IsOpen W ∧ Subtype.val ⁻¹' W = (e m).1 :=
      fun m ↦ isOpen_induced_iff.mp ((h𝒜 k).1 (e m).1 (h𝒯sub (e m).2))
    choose W hWo hWpre using hlift
    refine ⟨W, fun m ↦ (e m).1, fun m ↦ ⟨hWo m, h𝒯sub (e m).2, hWpre m⟩, fun p hpS ↦ ?_⟩
    obtain ⟨A, hA𝒯, hpA⟩ := mem_sUnion.mp (h𝒯cov.symm ▸ mem_univ (⟨p, hpS⟩ : S))
    obtain ⟨m, hm⟩ := he ⟨A, hA𝒯⟩
    refine mem_iUnion.mpr ⟨m, ?_⟩
    change (⟨p, hpS⟩ : S) ∈ Subtype.val ⁻¹' W m
    rw [hWpre m, hm]
    exact hpA
  choose W A hWA hSW using hcov
  let U : ℕ → Set (ℕ → Bool) := fun k ↦ ⋃ m, W k m
  let P : ℕ → ℕ → Set (ℕ → Bool) := fun k M ↦ ⋃ m < M, W k m
  have hUo : ∀ k, IsOpen (U k) := fun k ↦ isOpen_iUnion fun m ↦ (hWA k m).1
  have hPo : ∀ k M, IsOpen (P k M) := fun k M ↦
    isOpen_biUnion (s := {m : ℕ | m < M}) fun m _ ↦ (hWA k m).1
  have hM : ∀ k, ∃ M : ℕ, coinProdMeasure (U k \ P k M) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    have hPmono : Monotone (P k) := fun a b hab ↦
      iUnion₂_mono' fun m hm ↦ ⟨m, lt_of_lt_of_le hm hab, Subset.rfl⟩
    have hPU : (⋃ M, P k M) = U k := by
      ext x
      simp only [P, U, mem_iUnion, exists_prop]
      exact ⟨fun ⟨M, m, _, hx⟩ ↦ ⟨m, hx⟩, fun ⟨m, hx⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, hx⟩⟩
    have htend : Tendsto (fun M ↦ coinProdMeasure (P k M)) atTop (𝓝 (coinProdMeasure (U k))) := by
      simpa only [Function.comp_def, hPU] using
        MeasureTheory.tendsto_measure_iUnion_atTop (μ := coinProdMeasure) hPmono
    have hUfin : coinProdMeasure (U k) ≠ ⊤ := by
      have hle : coinProdMeasure (U k) ≤ 1 :=
        coinProdMeasure_univ ▸ measure_mono (subset_univ _)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by norm_num) (k + 1)
    by_cases hU0 : coinProdMeasure (U k) = 0
    · exact ⟨0, by rw [measure_mono_null Set.sdiff_subset hU0]; exact hpos⟩
    have hlt' : coinProdMeasure (U k) - (2⁻¹ : ℝ≥0∞) ^ (k + 1) < coinProdMeasure (U k) :=
      ENNReal.sub_lt_self hUfin hU0 hpos.ne'
    have hevt : ∀ᶠ M in atTop,
        coinProdMeasure (U k) - (2⁻¹ : ℝ≥0∞) ^ (k + 1) < coinProdMeasure (P k M) := by
      have hmem : Ioi (coinProdMeasure (U k) - (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ∈
          𝓝 (coinProdMeasure (U k)) := Ioi_mem_nhds hlt'
      exact htend hmem
    obtain ⟨M, hMlt⟩ := hevt.exists
    refine ⟨M, ?_⟩
    have hsub : P k M ⊆ U k := iUnion₂_subset fun m _ ↦ subset_iUnion (W k) m
    have hPmeas : NullMeasurableSet (P k M) coinProdMeasure := by
      have hPfin_meas : MeasurableSet (P k M) := by
        rw [eq_biUnion_finCyl_of_isOpen (hPo k M)]
        refine MeasurableSet.biUnion (to_countable _) fun p _ ↦ ?_
        have heq : finCyl p.1 p.2 = ⋂ i : Fin p.1, (fun x : ℕ → Bool ↦ x i.1) ⁻¹' {p.2 i} := by
          ext x; simp [finCyl]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          (MeasurableSet.singleton (p.2 i)).preimage (measurable_pi_apply i.1)
      exact hPfin_meas.nullMeasurableSet
    have hPfin : coinProdMeasure (P k M) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (coinProdMeasure_univ ▸ measure_mono (subset_univ _))
    rw [MeasureTheory.measure_sdiff hsub hPmeas hPfin]
    have hpow_ne_top : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := by simp
    have hadd : coinProdMeasure (U k) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) + coinProdMeasure (P k M) := by
      by_cases hle0 : coinProdMeasure (U k) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
      · exact lt_of_le_of_lt hle0
          (ENNReal.lt_add_right hpow_ne_top (lt_of_le_of_lt bot_le hMlt).ne')
      · have hle1 : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ coinProdMeasure (U k) := le_of_not_ge hle0
        exact (ENNReal.sub_lt_iff_lt_left hpow_ne_top hle1).mp hMlt
    exact ENNReal.sub_lt_of_lt_add (measure_mono hsub) hadd
  choose M hM_lt using hM
  let V : ℕ → Set (ℕ → Bool) := fun k ↦ P k (M k)
  have hUV_open : ∀ k, IsOpen (U k) ∧ IsOpen (V k) := fun k ↦ ⟨hUo k, hPo k (M k)⟩
  have hlim_null : coinProdMeasure (limSupDiff U V) = 0 := by
    have hle : ∀ r : ℕ, coinProdMeasure (limSupDiff U V) ≤ (2⁻¹ : ℝ≥0∞) ^ r := fun r ↦ by
      have hsub1 : limSupDiff U V ⊆ ⋃ k ≥ r, (U k \ V k) := iInter_subset _ r
      have hsub2 : (⋃ k ≥ r, (U k \ V k)) = ⋃ j : ℕ, (U (r + j) \ V (r + j)) := by
        ext x
        simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k - r, by rwa [Nat.add_sub_of_le hk]⟩,
          fun ⟨j, hxj⟩ ↦ ⟨r + j, Nat.le_add_right r j, hxj⟩⟩
      calc
        coinProdMeasure (limSupDiff U V) ≤
            coinProdMeasure (⋃ j : ℕ, (U (r + j) \ V (r + j))) := by
          rw [← hsub2]; exact measure_mono hsub1
        _ ≤ ∑' j : ℕ, coinProdMeasure (U (r + j) \ V (r + j)) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (r + j + 1) :=
          tsum_le_tsum fun j ↦ (hM_lt (r + j)).le
        _ = (2⁻¹ : ℝ≥0∞) ^ r * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [← pow_add, add_assoc]
        _ = (2⁻¹ : ℝ≥0∞) ^ r := by
          have hsum : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) = 1 := by
            rw [ENNReal.tsum_geometric_add_one]
            have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
              ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
            rw [h12]
            exact ENNReal.mul_inv_cancel (a := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by simp)
          rw [hsum, mul_one]
    have htend : Tendsto (fun r : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ r) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_bot_iff.mp <|
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)
  have hScnt : (S ∩ limSupDiff U V).Countable := hS U V hUV_open hlim_null
  let T : Set S := {p : S | p.1 ∈ limSupDiff U V}
  have hpre_cnt : ((Subtype.val : S → (ℕ → Bool)) ⁻¹' (S ∩ limSupDiff U V)).Countable :=
    hScnt.preimage Subtype.val_injective
  have hTsub : T ⊆ (Subtype.val : S → (ℕ → Bool)) ⁻¹' (S ∩ limSupDiff U V) :=
    fun p hp ↦ ⟨p.2, hp⟩
  have hTcnt : T.Countable := hpre_cnt.mono hTsub
  by_cases hTne : T.Nonempty
  · have : Countable T := hTcnt.to_subtype
    have : Nonempty T := hTne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat T
    have hex_m : ∀ (k i : ℕ), ∃ m : ℕ, (e i).1 ∈ A k m := fun k i ↦ by
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hSW k (e i).1.2)
      refine ⟨m, ?_⟩
      rw [← (hWA k m).2.2]
      exact hm
    choose mOf hmOf using hex_m
    let ℬ : ℕ → Set (Set S) := fun k ↦
      (A k '' {m | m < M k}) ∪ ((Finset.range (k + 1)).image fun i ↦ A k (mOf k i))
    refine ⟨ℬ, fun k ↦ ⟨?_, ?_⟩, fun p ↦ ?_⟩
    · refine union_subset ?_ ?_
      · rintro _ ⟨m, _, rfl⟩; exact (hWA k m).2.1
      · rintro _ hU
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
        exact (hWA k (mOf k i)).2.1
    · exact ((finite_lt_nat (M k)).image (A k)).union (Finset.finite_toSet _)
    · by_cases hpT : p ∈ T
      · obtain ⟨i, hi⟩ := he ⟨p, hpT⟩
        have hpi : (e i).1 = p := congrArg Subtype.val hi
        refine eventually_atTop.mpr ⟨i, fun k hk ↦ mem_sUnion.mpr ⟨A k (mOf k i), Or.inr ?_, ?_⟩⟩
        · exact Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
        · rw [← hpi]; exact hmOf k i
      · have hpnot : p.1 ∉ limSupDiff U V := hpT
        simp only [limSupDiff, mem_iInter, mem_iUnion, Set.mem_sdiff, exists_prop, not_forall,
          not_exists, not_and] at hpnot
        obtain ⟨r, hr⟩ := hpnot
        refine eventually_atTop.mpr ⟨r, fun k hk ↦ ?_⟩
        have hpUk : p.1 ∈ U k := hSW k p.2
        have hpVk : p.1 ∈ V k := by
          by_contra hpnotV
          exact hr k hk hpUk hpnotV
        obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.mp hpVk
        refine mem_sUnion.mpr ⟨A k m, Or.inl ⟨m, hm, rfl⟩, ?_⟩
        rw [← (hWA k m).2.2]
        exact hpm
  · rw [not_nonempty_iff_eq_empty] at hTne
    let ℬ : ℕ → Set (Set S) := fun k ↦ A k '' {m | m < M k}
    refine ⟨ℬ, fun k ↦ ⟨?_, (finite_lt_nat (M k)).image (A k)⟩, fun p ↦ ?_⟩
    · rintro _ ⟨m, _, rfl⟩; exact (hWA k m).2.1
    · have hpT : p ∉ T := by rw [hTne]; exact notMem_empty p
      have hpnot : p.1 ∉ limSupDiff U V := hpT
      simp only [limSupDiff, mem_iInter, mem_iUnion, Set.mem_sdiff, exists_prop, not_forall,
        not_exists, not_and] at hpnot
      obtain ⟨r, hr⟩ := hpnot
      refine eventually_atTop.mpr ⟨r, fun k hk ↦ ?_⟩
      have hpUk : p.1 ∈ U k := hSW k p.2
      have hpVk : p.1 ∈ V k := by
        by_contra hpnotV
        exact hr k hk hpUk hpnotV
      obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.mp hpVk
      refine mem_sUnion.mpr ⟨A k m, ⟨m, hm, rfl⟩, ?_⟩
      rw [← (hWA k m).2.2]
      exact hpm

end SierpinskiPairAndHurewicz

section UnionAndSquareFailure

private def consBool (b : Bool) (p : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => p k

private def tailBool (p : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ p (k + 1)

private lemma continuous_consBool (b : Bool) : Continuous (consBool b) := by
  refine continuous_pi fun k ↦ ?_
  cases k with
  | zero => exact continuous_const
  | succ k => exact continuous_apply k

private lemma continuous_tailBool : Continuous tailBool :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

private lemma isHurewiczSpace_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsHurewiczSpace A) (hB : IsHurewiczSpace B) :
    IsHurewiczSpace (↥(A ∪ B) : Type _) := by
  classical
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  let iA : A → (↥(A ∪ B)) := fun x ↦ ⟨x.1, Or.inl x.2⟩
  let iB : B → (↥(A ∪ B)) := fun x ↦ ⟨x.1, Or.inr x.2⟩
  have hiA : Continuous iA := continuous_inclusion subset_union_left
  have hiB : Continuous iB := continuous_inclusion subset_union_right
  let 𝒜A : ℕ → Set (Set A) := fun k ↦ (preimage iA) '' 𝒜 k
  let 𝒜B : ℕ → Set (Set B) := fun k ↦ (preimage iB) '' 𝒜 k
  have h𝒜A : ∀ k, (∀ U ∈ 𝒜A k, IsOpen U) ∧ ⋃₀ 𝒜A k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩; exact ((h𝒜 k).1 U hU).preimage hiA
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (iA x))
      exact mem_sUnion.mpr ⟨iA ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  have h𝒜B : ∀ k, (∀ U ∈ 𝒜B k, IsOpen U) ∧ ⋃₀ 𝒜B k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩; exact ((h𝒜 k).1 U hU).preimage hiB
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (iB x))
      exact mem_sUnion.mpr ⟨iB ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  obtain ⟨ℬA, hℬA, hevtA⟩ := (isHurewiczSpace_iff A).mp hA 𝒜A h𝒜A
  obtain ⟨ℬB, hℬB, hevtB⟩ := (isHurewiczSpace_iff B).mp hB 𝒜B h𝒜B
  choose fA hfA_mem hfA_eq using fun (k : ℕ) (V : ℬA k) ↦ (hℬA k).1 V.2
  choose fB hfB_mem hfB_eq using fun (k : ℕ) (V : ℬB k) ↦ (hℬB k).1 V.2
  let ℬ : ℕ → Set (Set ↥(A ∪ B)) := fun k ↦ range (fA k) ∪ range (fB k)
  refine ⟨ℬ, fun k ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · refine union_subset ?_ ?_
    · rintro _ ⟨V, rfl⟩; exact hfA_mem k V
    · rintro _ ⟨V, rfl⟩; exact hfB_mem k V
  · have : Finite (ℬA k) := (hℬA k).2.to_subtype
    have : Finite (ℬB k) := (hℬB k).2.to_subtype
    exact (finite_range _).union (finite_range _)
  · rcases x.2 with hxA | hxB
    · refine (hevtA ⟨x.1, hxA⟩).mono fun k hxk ↦ ?_
      obtain ⟨V, hVℬ, _⟩ := mem_sUnion.mp hxk
      refine mem_sUnion.mpr ⟨fA k ⟨V, hVℬ⟩, Or.inl ⟨⟨V, hVℬ⟩, rfl⟩, ?_⟩
      change ⟨x.1, hxA⟩ ∈ iA ⁻¹' fA k ⟨V, hVℬ⟩
      rwa [hfA_eq k ⟨V, hVℬ⟩]
    · refine (hevtB ⟨x.1, hxB⟩).mono fun k hxk ↦ ?_
      obtain ⟨V, hVℬ, _⟩ := mem_sUnion.mp hxk
      refine mem_sUnion.mpr ⟨fB k ⟨V, hVℬ⟩, Or.inr ⟨⟨V, hVℬ⟩, rfl⟩, ?_⟩
      change ⟨x.1, hxB⟩ ∈ iB ⁻¹' fB k ⟨V, hVℬ⟩
      rwa [hfB_eq k ⟨V, hVℬ⟩]

private lemma isHurewiczSpace_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} (hA : IsHurewiczSpace A) {f : X → Y} (hf : Continuous f) :
    IsHurewiczSpace (f '' A) := by
  classical
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  let g : A → (f '' A) := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  let 𝒜A : ℕ → Set (Set A) := fun k ↦ (preimage g) '' 𝒜 k
  have h𝒜A : ∀ k, (∀ U ∈ 𝒜A k, IsOpen U) ∧ ⋃₀ 𝒜A k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩; exact ((h𝒜 k).1 U hU).preimage hg
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (g x))
      exact mem_sUnion.mpr ⟨g ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  obtain ⟨ℬA, hℬA, hevt⟩ := (isHurewiczSpace_iff A).mp hA 𝒜A h𝒜A
  choose U hU𝒜 hUeq using fun (k : ℕ) (B : ℬA k) ↦ (hℬA k).1 B.2
  refine ⟨fun k ↦ range (U k), fun k ↦ ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨B, rfl⟩; exact hU𝒜 k B
  · have : Finite (ℬA k) := (hℬA k).2.to_subtype
    exact finite_range (U k)
  · obtain ⟨x, hxA, hyx⟩ := y.2
    refine (hevt ⟨x, hxA⟩).mono fun k hxk ↦ ?_
    obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp hxk
    refine mem_sUnion.mpr ⟨U k ⟨B, hBℬ⟩, ⟨⟨B, hBℬ⟩, rfl⟩, ?_⟩
    have hy_eq : y = g ⟨x, hxA⟩ := Subtype.ext hyx.symm
    rw [hy_eq]
    change (⟨x, hxA⟩ : A) ∈ g ⁻¹' U k ⟨B, hBℬ⟩
    rwa [hUeq k ⟨B, hBℬ⟩]

private lemma not_menger_of_everywhere_dominating {W : Type*} [TopologicalSpace W]
    {F : W → (ℕ → ℕ)} (hF_cont : Continuous F)
    (hF_dom : ∀ g : ℕ → ℕ, ∃ w : W, ∀ k : ℕ, g k < F w k) :
    ¬ ∀ 𝒜 : ℕ → Set (Set W), (∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set W), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ⋃ k, ⋃₀ ℬ k = univ := by
  classical
  intro hM
  let V : ℕ → ℕ → Set W := fun k m ↦ {w : W | F w k = m}
  let 𝒜 : ℕ → Set (Set W) := fun k ↦ range (V k)
  have h𝒜 : ∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun w ↦ mem_sUnion.mpr ⟨V k (F w k), ⟨F w k, rfl⟩, rfl⟩⟩
    rintro _ ⟨m, rfl⟩
    exact (isOpen_discrete {m}).preimage ((continuous_apply k).comp hF_cont)
  obtain ⟨ℬ, hℬ, hℬcov⟩ := hM 𝒜 h𝒜
  choose mOf hmOf using fun (k : ℕ) (U : ℬ k) ↦ (hℬ k).1 U.2
  let g : ℕ → ℕ := fun k ↦ (@Finset.univ (ℬ k) (hℬ k).2.fintype).sup (mOf k) + 1
  obtain ⟨w, hw_gt⟩ := hF_dom g
  obtain ⟨k, hwk⟩ := mem_iUnion.mp (hℬcov.symm ▸ mem_univ w)
  obtain ⟨U, hUk, hwU⟩ := mem_sUnion.mp hwk
  have hwV : w ∈ V k (mOf k ⟨U, hUk⟩) := by rwa [hmOf k ⟨U, hUk⟩]
  have hFk : F w k = mOf k ⟨U, hUk⟩ := hwV
  have hm_sup : mOf k ⟨U, hUk⟩ ≤ (@Finset.univ (ℬ k) (hℬ k).2.fintype).sup (mOf k) := by
    let _ : Fintype (ℬ k) := (hℬ k).2.fintype
    exact Finset.le_sup (f := mOf k) (Finset.mem_univ (⟨U, hUk⟩ : ℬ k))
  have hlt_k : F w k < g k := hFk ▸ Nat.lt_succ_of_le hm_sup
  exact (not_le_of_gt hlt_k) (hw_gt k).le

private lemma not_ufin_of_clopen_everywhere_dominating {Z : Type*} [TopologicalSpace Z]
    {W : Set Z} (hW : IsClopen W) {F : W → (ℕ → ℕ)} (hF_cont : Continuous F)
    (hF_dom : ∀ g : ℕ → ℕ, ∃ w : W, ∀ k : ℕ, g k < F w k) :
    ¬ HasUFinSelection (omegaCoversOf (IsOpen : Set Z → Prop))
        (openSeqCoversOf (IsOpen : Set Z → Prop)) ∧
    ¬ Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set Z | IsOpen U})
        (Topology.omegaCoversIn {U : Set Z | IsOpen U}) := by
  classical
  have hnot_menger_W := not_menger_of_everywhere_dominating hF_cont hF_dom
  have hMenger_of_seq :
      HasUFinSelection (omegaCoversOf (IsOpen : Set Z → Prop))
        (openSeqCoversOf (IsOpen : Set Z → Prop)) →
      ∀ 𝒜 : ℕ → Set (Set W), (∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set W), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ⋃ k, ⋃₀ ℬ k = univ := by
    intro hUfin 𝒜 h𝒜
    let 𝒞 : ℕ → Set (Set Z) := fun k ↦
      {U : Set Z | ∃ ℱ ⊆ 𝒜 k, ℱ.Finite ∧ U = Wᶜ ∪ ((Subtype.val : W → Z) '' ⋃₀ ℱ)}
    have h𝒞 : ∀ k, 𝒞 k ∈ omegaCoversOf (IsOpen : Set Z → Prop) := fun k ↦ by
      refine mem_omegaCoversOf_iff.mpr ⟨?_, fun G ↦ ?_⟩
      · rintro _ ⟨ℱ, hℱsub, _, rfl⟩
        exact hW.compl.isOpen.union
          (hW.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
            (isOpen_sUnion fun A hA ↦ (h𝒜 k).1 A (hℱsub hA)))
      · choose A hA𝒜 hxA using fun w : W ↦ mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ w)
        let Gw : Set W := Subtype.val ⁻¹' (G : Set Z)
        have hGw_fin : Gw.Finite := G.finite_toSet.preimage Subtype.val_injective.injOn
        let ℱ : Set (Set W) := A '' Gw
        refine ⟨Wᶜ ∪ ((Subtype.val : W → Z) '' ⋃₀ ℱ),
          ⟨ℱ, ?_, hGw_fin.image A, rfl⟩, fun z hzG ↦ ?_⟩
        · rintro _ ⟨w, _, rfl⟩; exact hA𝒜 w
        · by_cases hzW : z ∈ W
          · refine Or.inr ⟨⟨z, hzW⟩, mem_sUnion.mpr ⟨A ⟨z, hzW⟩, ?_, hxA ⟨z, hzW⟩⟩, rfl⟩
            exact ⟨⟨z, hzW⟩, hzG, rfl⟩
          · exact Or.inl hzW
    obtain ⟨𝒟, h𝒟, h𝒟cov⟩ := (hasUFinSelection_iff.mp hUfin) 𝒞 h𝒞
    have h𝒟_mem : ∀ (k : ℕ) (U : 𝒟 k),
        ∃ ℱ ⊆ 𝒜 k, ℱ.Finite ∧ U.1 = Wᶜ ∪ ((Subtype.val : W → Z) '' ⋃₀ ℱ) :=
      fun k U ↦ (h𝒟 k).1 U.2
    choose ℱ hℱsub hℱfin hℱeq using h𝒟_mem
    let ℬ : ℕ → Set (Set W) := fun k ↦ ⋃ U : 𝒟 k, ℱ k U
    refine ⟨ℬ, fun k ↦ ⟨iUnion_subset fun U ↦ hℱsub k U, ?_⟩, eq_univ_iff_forall.mpr fun w ↦ ?_⟩
    · have : Finite (𝒟 k) := (h𝒟 k).2.to_subtype
      exact finite_iUnion fun U ↦ hℱfin k U
    · obtain ⟨k, hwk⟩ := mem_iUnion.mp ((mem_openSeqCoversOf_iff.mp h𝒟cov).2.symm ▸ mem_univ w.1)
      obtain ⟨U, hU𝒟, hwU⟩ := mem_sUnion.mp hwk
      have hwU' : w.1 ∈ Wᶜ ∪ ((Subtype.val : W → Z) '' ⋃₀ ℱ k ⟨U, hU𝒟⟩) := by
        rwa [← hℱeq k ⟨U, hU𝒟⟩]
      rcases hwU' with hwNotW | ⟨w', hw', hww'⟩
      · exact (hwNotW w.2).elim
      · have hweq : w' = w := Subtype.ext hww'
        obtain ⟨A, hAℱ, hwA⟩ := mem_sUnion.mp (hweq ▸ hw')
        exact mem_iUnion.mpr ⟨k, mem_sUnion.mpr ⟨A, mem_iUnion.mpr ⟨⟨U, hU𝒟⟩, hAℱ⟩, hwA⟩⟩
  have hseq_of_union :
      Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set Z | IsOpen U})
        (Topology.omegaCoversIn {U : Set Z | IsOpen U}) →
      HasUFinSelection (omegaCoversOf (IsOpen : Set Z → Prop))
        (openSeqCoversOf (IsOpen : Set Z → Prop)) := by
    intro hUfin
    rw [hasUFinSelection_iff]
    intro 𝒜 h𝒜
    by_cases huniv : ∃ k, univ ∈ 𝒜 k
    · obtain ⟨k₀, hk₀⟩ := huniv
      refine ⟨fun k ↦ if k = k₀ then {univ} else ∅, fun k ↦ ?_,
        mem_openSeqCoversOf_iff.mpr ⟨fun k ↦ ?_, eq_univ_iff_forall.mpr fun z ↦ ?_⟩⟩
      · by_cases hk : k = k₀
        · subst hk; simpa using hk₀
        · simp [hk]
      · by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      · exact mem_iUnion.mpr ⟨k₀, by simp⟩
    · have h𝒜in : ∀ k, 𝒜 k ∈ Topology.omegaCoversIn {U : Set Z | IsOpen U} := fun k ↦ by
        have hk := mem_omegaCoversOf_iff.mp (h𝒜 k)
        refine Topology.mem_omegaCoversIn_iff.mpr ⟨hk.1, Topology.isOmegaCover_iff.mpr
          ⟨Topology.isProperCover_iff.mpr ⟨eq_univ_iff_forall.mpr fun z ↦ by
              obtain ⟨U, hU, hzU⟩ := hk.2 {z}
              exact mem_sUnion.mpr ⟨U, hU, hzU (by simp)⟩,
            fun hu ↦ huniv ⟨k, hu⟩⟩,
          hk.2⟩⟩
      obtain ⟨ℬ, hℬ, hres⟩ := (Topology.hasUnionFinSelection_iff.mp hUfin) 𝒜 h𝒜in
      refine ⟨ℬ, hℬ, mem_openSeqCoversOf_iff.mpr ⟨fun k ↦ isOpen_sUnion fun B hB ↦
        (mem_omegaCoversOf_iff.mp (h𝒜 k)).1 B ((hℬ k).1 hB), ?_⟩⟩
      rcases hres with hOm | ⟨k, hk⟩
      · rw [← sUnion_range]
        exact (Topology.isProperCover_iff.mp
          (Topology.isOmegaCover_iff.mp (Topology.mem_omegaCoversIn_iff.mp hOm).2).1).1
      · exact eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ⟨k, hk.symm ▸ mem_univ z⟩
  refine ⟨fun h ↦ hnot_menger_W (hMenger_of_seq h),
    fun h ↦ hnot_menger_W (hMenger_of_seq (hseq_of_union h))⟩

private lemma not_thetaUFin_seq_of_continuous_surj_regular {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (h1 : ¬ HasUFinSelection (omegaCoversOf (IsOpen : Set Y → Prop))
      (openSeqCoversOf (IsOpen : Set Y → Prop))) :
    ¬ HasUFinSelection (omegaCoversOf (IsThetaOpen : Set X → Prop))
        (omegaSeqCoversOf (IsThetaOpen : Set X → Prop)) := by
  classical
  have htheta_of_open : ∀ U : Set Y, IsOpen U → IsThetaOpen U := fun U hU ↦
    isOpen_thetaTopology_iff.mp (by rwa [thetaTopology_eq_self])
  have hf_theta : ∀ U : Set Y, IsOpen U → IsThetaOpen (f ⁻¹' U) := fun U hU ↦
    (IsThetaContinuous.of_continuous hf_cont).isThetaOpen_preimage (htheta_of_open U hU)
  intro hUfin
  apply h1
  rw [hasUFinSelection_iff] at hUfin ⊢
  intro 𝒜 h𝒜
  let 𝒜X : ℕ → Set (Set X) := fun k ↦ (preimage f) '' 𝒜 k
  have h𝒜X : ∀ k, 𝒜X k ∈ omegaCoversOf (IsThetaOpen : Set X → Prop) := fun k ↦ by
    have hk := mem_omegaCoversOf_iff.mp (h𝒜 k)
    refine mem_omegaCoversOf_iff.mpr ⟨?_, fun F ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩; exact hf_theta U (hk.1 U hU)
    · obtain ⟨U, hU, hFU⟩ := hk.2 (F.image f)
      refine ⟨f ⁻¹' U, ⟨U, hU, rfl⟩,
        fun x hx ↦ hFU (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx))⟩
  obtain ⟨ℬX, hℬX, hℬom⟩ := hUfin 𝒜X h𝒜X
  choose U hU𝒜 hUeq using fun (k : ℕ) (B : ℬX k) ↦ (hℬX k).1 B.2
  let ℬ : ℕ → Set (Set Y) := fun k ↦ range (U k)
  refine ⟨ℬ, fun k ↦ ⟨?_, ?_⟩, mem_openSeqCoversOf_iff.mpr ⟨fun k ↦ ?_, ?_⟩⟩
  · rintro _ ⟨B, rfl⟩; exact hU𝒜 k B
  · have : Finite (ℬX k) := (hℬX k).2.to_subtype
    exact finite_range (U k)
  · exact isOpen_sUnion fun V hV ↦ by
      obtain ⟨B, rfl⟩ := hV
      exact (mem_omegaCoversOf_iff.mp (h𝒜 k)).1 _ (hU𝒜 k B)
  · refine eq_univ_iff_forall.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf_surj y
    obtain ⟨k, hxk⟩ := (mem_omegaSeqCoversOf_iff.mp hℬom).2 {x}
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hx_mem : x ∈ ⋃₀ ℬX k := hxk (by simp)
    obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp hx_mem
    refine mem_sUnion.mpr ⟨U k ⟨B, hBℬ⟩, ⟨⟨B, hBℬ⟩, rfl⟩, ?_⟩
    have hx_pre : x ∈ f ⁻¹' U k ⟨B, hBℬ⟩ := (hUeq k ⟨B, hBℬ⟩).symm ▸ hxB
    exact hx_pre

private lemma not_thetaUFin_union_of_continuous_surj_regular {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (h2 : ¬ Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set Y | IsOpen U})
      (Topology.omegaCoversIn {U : Set Y | IsOpen U})) :
    ¬ Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
        (Topology.omegaCoversIn {U : Set X | IsThetaOpen U}) := by
  classical
  have htheta_of_open : ∀ U : Set Y, IsOpen U → IsThetaOpen U := fun U hU ↦
    isOpen_thetaTopology_iff.mp (by rwa [thetaTopology_eq_self])
  have hf_theta : ∀ U : Set Y, IsOpen U → IsThetaOpen (f ⁻¹' U) := fun U hU ↦
    (IsThetaContinuous.of_continuous hf_cont).isThetaOpen_preimage (htheta_of_open U hU)
  intro hUfin
  apply h2
  rw [Topology.hasUnionFinSelection_iff] at hUfin ⊢
  intro 𝒜 h𝒜
  let 𝒜X : ℕ → Set (Set X) := fun k ↦ (preimage f) '' 𝒜 k
  have h𝒜X : ∀ k, 𝒜X k ∈ Topology.omegaCoversIn {U : Set X | IsThetaOpen U} := fun k ↦ by
    have hk := Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)
    have hkom := Topology.isOmegaCover_iff.mp hk.2
    have hkprop := Topology.isProperCover_iff.mp hkom.1
    refine Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
      Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩, fun F ↦ ?_⟩⟩
    · rintro _ ⟨U, hU, rfl⟩; exact hf_theta U (hk.1 hU)
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨U, hU, hxU⟩ := hkom.1.exists_mem (f x)
      exact mem_sUnion.mpr ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
    · rintro ⟨U, hU, hpre⟩
      have hUuniv : U = univ := eq_univ_iff_forall.mpr fun y ↦ by
        obtain ⟨x, rfl⟩ := hf_surj y
        have hxpre : x ∈ f ⁻¹' U := hpre.symm ▸ mem_univ x
        exact hxpre
      exact hkprop.2 (hUuniv ▸ hU)
    · obtain ⟨U, hU, hFU⟩ := hkom.2 (F.image f)
      exact ⟨f ⁻¹' U, ⟨U, hU, rfl⟩,
        fun x hx ↦ hFU (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx))⟩
  obtain ⟨ℬX, hℬX, hres⟩ := hUfin 𝒜X h𝒜X
  choose U hU𝒜 hUeq using fun (k : ℕ) (B : ℬX k) ↦ (hℬX k).1 B.2
  let ℬ : ℕ → Set (Set Y) := fun k ↦ range (U k)
  refine ⟨ℬ, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨B, rfl⟩; exact hU𝒜 k B
  · have : Finite (ℬX k) := (hℬX k).2.to_subtype
    exact finite_range (U k)
  · have himg : ∀ k, f '' ⋃₀ ℬX k = ⋃₀ ℬ k := fun k ↦ by
      ext y
      obtain ⟨x, rfl⟩ := hf_surj y
      simp only [mem_image, mem_sUnion, ℬ, mem_range]
      constructor
      · rintro ⟨x', ⟨B, hB, hx'B⟩, hfx⟩
        refine ⟨U k ⟨B, hB⟩, ⟨⟨B, hB⟩, rfl⟩, ?_⟩
        rw [← hfx]
        have hx'pre : x' ∈ f ⁻¹' U k ⟨B, hB⟩ := (hUeq k ⟨B, hB⟩).symm ▸ hx'B
        exact hx'pre
      · rintro ⟨V, ⟨B, rfl⟩, hxU⟩
        have hxB : x ∈ B.1 := (hUeq k B) ▸ hxU
        exact ⟨x, ⟨B.1, B.2, hxB⟩, rfl⟩
    have hsurj_cov : ∀ k, ⋃₀ ℬX k = univ → ⋃₀ ℬ k = univ := fun k hk ↦ by
      rw [← himg k, hk, image_univ_of_surjective hf_surj]
    by_cases huniv : ∃ k, ⋃₀ ℬ k = univ
    · exact Or.inr huniv
    · rcases hres with hOm | ⟨k, hk⟩
      · have hOm' := Topology.isOmegaCover_iff.mp (Topology.mem_omegaCoversIn_iff.mp hOm).2
        refine Or.inl (Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
          Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩)
        · rintro _ ⟨k, rfl⟩
          exact isOpen_sUnion fun V hV ↦ by
            obtain ⟨B, rfl⟩ := hV
            exact (Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)).1 (hU𝒜 k B)
        · refine eq_univ_iff_forall.mpr fun y ↦ ?_
          obtain ⟨x, rfl⟩ := hf_surj y
          obtain ⟨W, ⟨k, rfl⟩, hxW⟩ := hOm'.1.exists_mem x
          exact mem_sUnion.mpr ⟨⋃₀ ℬ k, ⟨k, rfl⟩, (himg k) ▸ ⟨x, hxW, rfl⟩⟩
        · rintro ⟨k, hk⟩; exact huniv ⟨k, hk⟩
        · intro F
          choose pre hpre using hf_surj
          obtain ⟨W, ⟨k, rfl⟩, hFW⟩ := hOm'.2 (F.image pre)
          refine ⟨⋃₀ ℬ k, ⟨k, rfl⟩, fun y hy ↦ ?_⟩
          rw [← himg k]
          exact ⟨pre y, hFW (Finset.mem_coe.mpr (Finset.mem_image_of_mem pre hy)), hpre y⟩
      · exact absurd (hsurj_cov k hk) (fun h ↦ huniv ⟨k, h⟩)

end UnionAndSquareFailure

section MainCounterexampleTheorem

private lemma exists_hurewicz_subset_not_sq_ufin_of_ch (hCH : Cardinal.ContinuumHypothesis) :
    ∃ Y : Set (ℕ → Bool), Y.Nonempty ∧ IsHurewiczSpace Y ∧
      ¬ HasUFinSelection (omegaCoversOf (IsOpen : Set (Fin 2 → Y) → Prop))
          (openSeqCoversOf (IsOpen : Set (Fin 2 → Y) → Prop)) ∧
      ¬ Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set (Fin 2 → Y) | IsOpen U})
          (Topology.omegaCoversIn {U : Set (Fin 2 → Y) | IsOpen U}) := by
  classical
  obtain ⟨x, y, d, hd_surj, hxy_p1, hxy_sierp⟩ := exists_sierpinskiPair_of_ch hCH
  let S1 : Set (ℕ → Bool) := range x
  let S2 : Set (ℕ → Bool) := range y
  have hS1_hur : IsHurewiczSpace S1 := isHurewiczSpace_of_countable_inter_limSupDiff
    fun U V hUV hnull ↦ (hxy_sierp U V hUV hnull).1
  have hS2_hur : IsHurewiczSpace S2 := isHurewiczSpace_of_countable_inter_limSupDiff
    fun U V hUV hnull ↦ (hxy_sierp U V hUV hnull).2
  let Y : Set (ℕ → Bool) := consBool false '' S1 ∪ consBool true '' S2
  have hY_hur : IsHurewiczSpace Y := isHurewiczSpace_union
    (isHurewiczSpace_image hS1_hur (continuous_consBool false))
    (isHurewiczSpace_image hS2_hur (continuous_consBool true))
  have hY_ne : Y.Nonempty := by
    obtain ⟨α⟩ := (inferInstance : Nonempty FirstUncountableOrdinal)
    exact ⟨consBool false (x α), Or.inl ⟨x α, ⟨α, rfl⟩, rfl⟩⟩
  let W : Set (Fin 2 → Y) := {p : Fin 2 → Y | (p 0).1 0 = false ∧ (p 1).1 0 = true}
  have hW_clopen : IsClopen W := by
    have heq : W =
        ((fun p : Fin 2 → Y ↦ (p 0).1 0) ⁻¹' {false}) ∩
          ((fun p : Fin 2 → Y ↦ (p 1).1 0) ⁻¹' {true}) := by
      ext p; simp [W]
    rw [heq]
    have hc0 : Continuous fun p : Fin 2 → Y ↦ (p 0).1 0 :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_apply 0))
    have hc1 : Continuous fun p : Fin 2 → Y ↦ (p 1).1 0 :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_apply 1))
    exact ((isClopen_discrete {false}).preimage hc0).inter
      ((isClopen_discrete {true}).preimage hc1)
  have hW_p1 : ∀ p ∈ W, bxor (tailBool (p 0).1) (tailBool (p 1).1) ∈ P1 := by
    rintro p ⟨hp0, hp1⟩
    rcases (p 0).2 with ⟨u, hu, heq0⟩ | ⟨v, _, heq0⟩
    · rcases (p 1).2 with ⟨u', _, heq1⟩ | ⟨v', hv', heq1⟩
      · exfalso
        have hfalse : (p 1).1 0 = false := by rw [← heq1]; rfl
        rw [hfalse] at hp1
        exact Bool.noConfusion hp1
      · obtain ⟨α, rfl⟩ := hu
        obtain ⟨β, rfl⟩ := hv'
        have ht0 : tailBool (p 0).1 = x α := by rw [← heq0]; rfl
        have ht1 : tailBool (p 1).1 = y β := by rw [← heq1]; rfl
        rw [ht0, ht1]
        exact (hxy_p1 α β).1
    · exfalso
      have htrue : (p 0).1 0 = true := by rw [← heq0]; rfl
      rw [htrue] at hp0
      exact Bool.noConfusion hp0
  let F : W → (ℕ → ℕ) := fun p ↦
    enumTrue ⟨bxor (tailBool (p.1 0).1) (tailBool (p.1 1).1), hW_p1 p.1 p.2⟩
  have hF_cont : Continuous F := by
    let mapP1 : W → P1 := fun p ↦ ⟨bxor (tailBool (p.1 0).1) (tailBool (p.1 1).1), hW_p1 p.1 p.2⟩
    have hxor_cont : Continuous (fun q : Bool × Bool ↦ xor q.1 q.2) :=
      continuous_of_discreteTopology
    have hw0 : Continuous fun p : W ↦ (p.1 0).1 :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
    have hw1 : Continuous fun p : W ↦ (p.1 1).1 :=
      continuous_subtype_val.comp ((continuous_apply 1).comp continuous_subtype_val)
    have hc0 : ∀ k : ℕ, Continuous fun p : W ↦ tailBool (p.1 0).1 k := fun k ↦
      (continuous_apply k).comp (continuous_tailBool.comp hw0)
    have hc1 : ∀ k : ℕ, Continuous fun p : W ↦ tailBool (p.1 1).1 k := fun k ↦
      (continuous_apply k).comp (continuous_tailBool.comp hw1)
    have hm : Continuous mapP1 := Continuous.subtype_mk
      (continuous_pi fun k ↦ hxor_cont.comp ((hc0 k).prodMk (hc1 k))) _
    exact continuous_enumTrue.comp hm
  have hF_dom : ∀ g : ℕ → ℕ, ∃ w : W, ∀ k : ℕ, g k < F w k := by
    intro g
    obtain ⟨α, hα⟩ := hd_surj (fun k ↦ g k + 1)
    have hp0Y : consBool false (x α) ∈ Y := Or.inl ⟨x α, ⟨α, rfl⟩, rfl⟩
    have hp1Y : consBool true (y α) ∈ Y := Or.inr ⟨y α, ⟨α, rfl⟩, rfl⟩
    let p : Fin 2 → Y := fun i ↦ if i = 0 then ⟨consBool false (x α), hp0Y⟩ else
      ⟨consBool true (y α), hp1Y⟩
    have hpW : p ∈ W := ⟨by simp [p, consBool], by simp [p, consBool]⟩
    refine ⟨⟨p, hpW⟩, fun k ↦ ?_⟩
    have hp0t : tailBool (p 0).1 = x α := rfl
    have hp1t : tailBool (p 1).1 = y α := rfl
    have heq : (⟨bxor (tailBool (p 0).1) (tailBool (p 1).1), hW_p1 p hpW⟩ : P1) =
        ⟨bxor (x α) (y α), (hxy_p1 α α).1⟩ := Subtype.ext (congrArg₂ bxor hp0t hp1t)
    have hle := (hxy_p1 α α).2 rfl k
    have hdk : d α k = g k + 1 := congrFun hα k
    have hFk : F ⟨p, hpW⟩ k = enumTrue ⟨bxor (x α) (y α), (hxy_p1 α α).1⟩ k := by
      dsimp only [F]
      rw [heq]
    rw [hFk]
    omega
  obtain ⟨hnot1, hnot2⟩ := not_ufin_of_clopen_everywhere_dominating hW_clopen hF_cont hF_dom
  exact ⟨Y, hY_ne, hY_hur, hnot1, hnot2⟩

private lemma exists_extremallyDisconnected_perfect_onto {Y : Set (ℕ → Bool)} (hYne : Y.Nonempty) :
    ∃ (E : Type) (_ : TopologicalSpace E) (πE : E → Y),
      ExtremallyDisconnected E ∧ Continuous πE ∧ Function.Surjective πE ∧
      IsClosedMap πE ∧ ∀ z : Y, IsCompact (πE ⁻¹' {z}) := by
  classical
  have : SeparableSpace Y := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have hD_ne : D.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hYne
    exact (hD_dense.inter_open_nonempty univ isOpen_univ ⟨⟨y₀, hy₀⟩, mem_univ _⟩).imp
      fun d ⟨_, hd⟩ ↦ hd
  have : Countable D := hD_cnt.to_subtype
  have : Nonempty D := hD_ne.to_subtype
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat D
  let g0 : ℕ → (ℕ → Bool) := fun n ↦ (q n).1.1
  let π : StoneCech ℕ → (ℕ → Bool) := stoneCechExtend (continuous_of_discreteTopology (f := g0))
  have hπ_cont : Continuous π := continuous_stoneCechExtend _
  have hπ_ext : ∀ n : ℕ, π (stoneCechUnit n) = (q n).1.1 := fun n ↦
    stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := g0)) n
  have hY_sub_range : Y ⊆ range π := by
    have hclosed : IsClosed (range π) := by
      rw [← image_univ]
      exact (isCompact_univ.image hπ_cont).isClosed
    have hD_sub_Y : (Subtype.val '' D : Set (ℕ → Bool)) ⊆ range π := fun z hz ↦ by
      obtain ⟨d', hd', rfl⟩ := hz
      obtain ⟨n, hn⟩ := hq_surj ⟨d', hd'⟩
      exact ⟨stoneCechUnit n, (hπ_ext n).trans (congrArg (fun a : D ↦ a.1.1) hn)⟩
    have hY_cl : Y ⊆ closure (Subtype.val '' D : Set (ℕ → Bool)) := fun z hz ↦ by
      have hz_mem : (⟨z, hz⟩ : Y) ∈ closure D := hD_dense.closure_eq ▸ mem_univ _
      rw [mem_closure_iff]
      intro U hUo hzU
      obtain ⟨d', hdU, hd'⟩ := mem_closure_iff.mp hz_mem (Subtype.val ⁻¹' U)
        (hUo.preimage continuous_subtype_val) hzU
      exact ⟨d'.1, hdU, ⟨d', hd', rfl⟩⟩
    exact hY_cl.trans (closure_minimal hD_sub_Y hclosed)
  let E : Set (StoneCech ℕ) := π ⁻¹' Y
  have hE_dense : Dense E := denseRange_stoneCechUnit.mono (by
    rintro _ ⟨n, rfl⟩
    change π (stoneCechUnit n) ∈ Y
    rw [hπ_ext n]
    exact (q n).1.2)
  have hED_sc : ExtremallyDisconnected (StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected StoneCech.projective
  have hED_E : ExtremallyDisconnected E := by
    refine ⟨fun U hU ↦ ?_⟩
    obtain ⟨O, hOo, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU
    have hcl : closure ((Subtype.val : E → StoneCech ℕ) ⁻¹' O) =
        (Subtype.val : E → StoneCech ℕ) ⁻¹' closure O := by
      refine Subset.antisymm
        (closure_minimal (fun x (hx : x.1 ∈ O) ↦ subset_closure hx)
          (isClosed_closure.preimage continuous_subtype_val))
        fun x hx ↦ mem_closure_iff.mpr fun U' hU'o hxU' ↦ ?_
      obtain ⟨V, hVo, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU'o
      obtain ⟨z, hzV, hzO⟩ := mem_closure_iff.mp hx V hVo hxU'
      obtain ⟨w, ⟨hwV, hwO⟩, hwE⟩ :=
        hE_dense.inter_open_nonempty (V ∩ O) (hVo.inter hOo) ⟨z, hzV, hzO⟩
      exact ⟨⟨w, hwE⟩, hwV, hwO⟩
    rw [hcl]
    exact (hED_sc.open_closure O hOo).preimage continuous_subtype_val
  let πE : E → Y := fun x ↦ ⟨π x.1, x.2⟩
  have hπE_cont : Continuous πE := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hπE_surj : Function.Surjective πE := fun z ↦ by
    obtain ⟨w, hw⟩ := hY_sub_range z.2
    have hwE : w ∈ E := by change π w ∈ Y; rw [hw]; exact z.2
    exact ⟨⟨w, hwE⟩, Subtype.ext hw⟩
  have hπE_closed : IsClosedMap πE := fun F hFc ↦ by
    obtain ⟨C, hCc, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp hFc
    have himg_closed : IsClosed (π '' C) := (hCc.isCompact.image hπ_cont).isClosed
    have heq : πE '' ((Subtype.val : E → StoneCech ℕ) ⁻¹' C) =
        (Subtype.val : Y → (ℕ → Bool)) ⁻¹' (π '' C) := by
      ext z
      simp only [mem_image, mem_preimage, Subtype.exists]
      refine ⟨fun ⟨w, hwE, hwC, hwz⟩ ↦ ⟨w, hwC, congrArg Subtype.val hwz⟩,
        fun ⟨w, hwC, hwz⟩ ↦ ⟨w, ?_, hwC, Subtype.ext hwz⟩⟩
      change π w ∈ Y
      rw [hwz]
      exact z.2
    rw [heq]
    exact himg_closed.preimage continuous_subtype_val
  have hπE_fib : ∀ z : Y, IsCompact (πE ⁻¹' {z}) := fun z ↦ by
    rw [Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff]
    have heq : (Subtype.val : E → StoneCech ℕ) '' (πE ⁻¹' {z}) = π ⁻¹' {z.1} := by
      ext w
      simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
      refine ⟨fun ⟨u, _, huz, huw⟩ ↦ huw ▸ congrArg Subtype.val huz, fun hw ↦ ?_⟩
      have hwE : w ∈ E := by change π w ∈ Y; rw [hw]; exact z.2
      exact ⟨w, hwE, Subtype.ext hw, rfl⟩
    rw [heq]
    exact (isClosed_singleton.preimage hπ_cont).isCompact
  exact ⟨E, inferInstance, πE, hED_E, hπE_cont, hπE_surj, hπE_closed, hπE_fib⟩

private lemma isHurewiczSpace_of_perfect {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsHurewiczSpace Y) {f : X → Y} (hf_closed : IsClosedMap f)
    (hf_fib : ∀ z : Y, IsCompact (f ⁻¹' {z})) :
    IsHurewiczSpace X := by
  classical
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  have hfib : ∀ (k : ℕ) (z : Y),
      ∃ ℱ : Set (Set X), ℱ ⊆ 𝒜 k ∧ ℱ.Finite ∧ f ⁻¹' {z} ⊆ ⋃₀ ℱ := fun k z ↦ by
    obtain ⟨t, ht⟩ := (hf_fib z).elim_finite_subcover (fun A : 𝒜 k ↦ (A : Set X))
      (fun A ↦ (h𝒜 k).1 A.1 A.2) (fun w _ ↦ by
        obtain ⟨A, hA𝒜, hwA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ w)
        exact mem_iUnion.mpr ⟨⟨A, hA𝒜⟩, hwA⟩)
    refine ⟨Subtype.val '' (t : Set (𝒜 k)), ?_, t.finite_toSet.image Subtype.val,
      ht.trans fun w hw ↦ ?_⟩
    · rintro _ ⟨A, _, rfl⟩; exact A.2
    · obtain ⟨A, hAt, hwA⟩ := mem_iUnion₂.mp hw
      exact mem_sUnion.mpr ⟨A.1, ⟨A, hAt, rfl⟩, hwA⟩
  choose ℱ hℱ_sub hℱ_fin hℱ_cov using hfib
  let V : ℕ → Y → Set Y := fun k z ↦ (f '' (⋃₀ ℱ k z)ᶜ)ᶜ
  have hVo : ∀ k z, IsOpen (V k z) := fun k z ↦ by
    have ho : IsOpen (⋃₀ ℱ k z) := isOpen_sUnion fun A hA ↦ (h𝒜 k).1 A (hℱ_sub k z hA)
    exact (hf_closed _ ho.isClosed_compl).isOpen_compl
  have hzV : ∀ k z, z ∈ V k z := fun k z hmem ↦ by
    obtain ⟨w, hw_not, hwz⟩ := hmem
    exact hw_not (hℱ_cov k z hwz)
  have hV_pre : ∀ k z, f ⁻¹' (V k z) ⊆ ⋃₀ ℱ k z := fun k z w hw ↦ by
    by_contra hw_not
    exact hw ⟨w, hw_not, rfl⟩
  let 𝒲 : ℕ → Set (Set Y) := fun k ↦ range (V k)
  have h𝒲 : ∀ k, (∀ W ∈ 𝒲 k, IsOpen W) ∧ ⋃₀ 𝒲 k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun z ↦ mem_sUnion.mpr ⟨V k z, ⟨z, rfl⟩, hzV k z⟩⟩
    rintro _ ⟨z, rfl⟩
    exact hVo k z
  obtain ⟨𝒢, h𝒢, hevt⟩ := (isHurewiczSpace_iff Y).mp hY 𝒲 h𝒲
  choose zOf hzOf using fun (k : ℕ) (W : 𝒢 k) ↦ (h𝒢 k).1 W.2
  let ℬ : ℕ → Set (Set X) := fun k ↦ ⋃ W : 𝒢 k, ℱ k (zOf k W)
  refine ⟨ℬ, fun k ↦ ⟨iUnion_subset fun W ↦ hℱ_sub k (zOf k W), ?_⟩, fun w ↦ ?_⟩
  · have : Finite (𝒢 k) := (h𝒢 k).2.to_subtype
    exact finite_iUnion fun W ↦ hℱ_fin k (zOf k W)
  · refine (hevt (f w)).mono fun k hwk ↦ ?_
    obtain ⟨W, hW𝒢, hwW⟩ := mem_sUnion.mp hwk
    have hwV : f w ∈ V k (zOf k ⟨W, hW𝒢⟩) := by rwa [hzOf k ⟨W, hW𝒢⟩]
    obtain ⟨A, hAℱ, hwA⟩ := mem_sUnion.mp (hV_pre k (zOf k ⟨W, hW𝒢⟩) hwV)
    exact mem_sUnion.mpr ⟨A, mem_iUnion.mpr ⟨⟨W, hW𝒢⟩, hAℱ⟩, hwA⟩

/-- Counterexample under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`) refuting the
literal printed statements of **Theorem 2.13 (`\label{AG}`, lines 253--260)** and **Corollary 2.14
(`\label{BHO}`, lines 262--264)** of `arXiv:2307.00487v1`: there exists an extremally disconnected
topological space $E$ that is $\theta$-Hurewicz (and therefore satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ in both the canonical
`Topology.HasUnionFinSelection` formulation and the sequential `HasUFinSelection` formulation),
yet $E^2 = (\mathrm{Fin}\ 2 \to E)$ fails both formulations of
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$. -/
theorem exists_extremallyDisconnected_thetaOmegaUFin_not_sq_of_ch
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (E : Type) (t : TopologicalSpace E),
      @ExtremallyDisconnected E t ∧
      @IsThetaHurewiczSpace E t ∧
      @Topology.HasUnionFinSelection E
        (Topology.omegaCoversIn {U : Set E | @IsThetaOpen E t U})
        (Topology.omegaCoversIn {U : Set E | @IsThetaOpen E t U}) ∧
      @HasUFinSelection E
        (omegaCoversOf (fun U ↦ @IsThetaOpen E t U))
        (omegaSeqCoversOf (fun U ↦ @IsThetaOpen E t U)) ∧
      ¬ @Topology.HasUnionFinSelection (Fin 2 → E)
        (Topology.omegaCoversIn {U : Set (Fin 2 → E) |
          @IsThetaOpen (Fin 2 → E) (@Pi.topologicalSpace _ _ (fun _ ↦ t)) U})
        (Topology.omegaCoversIn {U : Set (Fin 2 → E) |
          @IsThetaOpen (Fin 2 → E) (@Pi.topologicalSpace _ _ (fun _ ↦ t)) U}) ∧
      ¬ @HasUFinSelection (Fin 2 → E)
        (omegaCoversOf (fun U ↦
          @IsThetaOpen (Fin 2 → E) (@Pi.topologicalSpace _ _ (fun _ ↦ t)) U))
        (omegaSeqCoversOf (fun U ↦
          @IsThetaOpen (Fin 2 → E) (@Pi.topologicalSpace _ _ (fun _ ↦ t)) U)) := by
  classical
  obtain ⟨Y, hY_ne, hY_hur, hY2_not1, hY2_not2⟩ := exists_hurewicz_subset_not_sq_ufin_of_ch hCH
  obtain ⟨E, instE, πE, hED_E, hπE_cont, hπE_surj, hπE_closed, hπE_fib⟩ :=
    exists_extremallyDisconnected_perfect_onto hY_ne
  let _ : TopologicalSpace E := instE
  have hE_hur : IsHurewiczSpace E := isHurewiczSpace_of_perfect hY_hur hπE_closed hπE_fib
  have hE_thetaHur : IsThetaHurewiczSpace E := hE_hur.isThetaHurewiczSpace
  have hE_can : Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set E | IsThetaOpen U})
      (Topology.omegaCoversIn {U : Set E | IsThetaOpen U}) :=
    (isThetaHurewiczSpace_iff_hasUnionFinSelection_thetaOmega_gamma.mp hE_thetaHur).mono
      Subset.rfl (Topology.gammaCoversIn_subset_omegaCoversIn _)
  have hE_seq : HasUFinSelection (omegaCoversOf (IsThetaOpen : Set E → Prop))
      (omegaSeqCoversOf (IsThetaOpen : Set E → Prop)) := by
    rw [hasUFinSelection_iff]
    intro 𝒜 h𝒜
    obtain ⟨ℬ, hℬ, hℬγ⟩ :=
      hasUFinSelection_iff.mp (isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega.mp hE_thetaHur)
        𝒜 h𝒜
    exact ⟨ℬ, hℬ, gammaSeqCoversOf_subset_omegaSeqCoversOf hℬγ⟩
  let πE2 : (Fin 2 → E) → (Fin 2 → Y) := fun p i ↦ πE (p i)
  have hπE2_cont : Continuous πE2 := continuous_pi fun i ↦ hπE_cont.comp (continuous_apply i)
  have hπE2_surj : Function.Surjective πE2 := fun p ↦ by
    choose g hg using fun i : Fin 2 ↦ hπE_surj (p i)
    exact ⟨g, funext hg⟩
  have hE2_not_seq :=
    not_thetaUFin_seq_of_continuous_surj_regular hπE2_cont hπE2_surj hY2_not1
  have hE2_not_can :=
    not_thetaUFin_union_of_continuous_surj_regular hπE2_cont hπE2_surj hY2_not2
  exact ⟨E, instE, hED_E, hE_thetaHur, hE_can, hE_seq, hE2_not_can, hE2_not_seq⟩

end MainCounterexampleTheorem

end Papers.arxiv_2307_00487

