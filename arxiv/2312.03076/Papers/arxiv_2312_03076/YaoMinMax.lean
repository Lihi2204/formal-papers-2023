module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.SendFin
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's Min-Max Principle and Protocol Finiteness

This module proves finiteness of bounded-depth communication protocols (`finite_protoDepthLe`),
deterministic averaging (`exists_det_proto_ge_advDist`), Yao's four min-max identities
(`yao_adv`, `yao_suc`, `yao_advRounds`, `yao_sucRounds`, `main.tex:195-199`) via Farkas' lemma
(`Matrix.not_exists_mulVec_le_iff`), and equivalence / player-swap transport lemmas.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF Matrix
open scoped ENNReal

/-! ### Finite bounded-depth canonical protocol trees -/

section CanonProto

/-- Pushforward of `PMF.toOuterMeasure` along any function `f`. -/
theorem pmf_toOuterMeasure_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  change (p.bind fun a => PMF.pure (f a)).toOuterMeasure s = _
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : f a ∈ s <;> simp [Set.indicator, Set.mem_preimage, ha]

/-- Canonical finite-index family of deterministic protocols of depth at most `d`. -/
inductive CanonProto.{u, v, w} (X : Type u) (Y : Type v) (Z : Type w) : ℕ → Type (max u v w)
  | output {d : ℕ} (z : Z) : CanonProto X Y Z d
  | alice {d : ℕ} (send : X → Bool) (p₀ p₁ : CanonProto X Y Z d) : CanonProto X Y Z (d + 1)
  | bob {d : ℕ} (send : Y → Bool) (p₀ p₁ : CanonProto X Y Z d) : CanonProto X Y Z (d + 1)

/-- Interpret a canonical bounded-depth tree as a `Protocol X Y Z`. -/
def CanonProto.toProto {X Y Z : Type*} : ∀ {d : ℕ}, CanonProto X Y Z d → Protocol X Y Z
  | _, .output z => .output z
  | _, .alice send c₀ c₁ => .alice send c₀.toProto c₁.toProto
  | _, .bob send c₀ c₁ => .bob send c₀.toProto c₁.toProto

theorem CanonProto.depth_toProto {X Y Z : Type*} :
    ∀ {d : ℕ} (c : CanonProto X Y Z d), c.toProto.depth ≤ d
  | _, .output _ => by simp [CanonProto.toProto]
  | _, .alice _ c₀ c₁ => by
    simp only [CanonProto.toProto, Protocol.depth_alice]
    have h₀ := c₀.depth_toProto
    have h₁ := c₁.depth_toProto
    omega
  | _, .bob _ c₀ c₁ => by
    simp only [CanonProto.toProto, Protocol.depth_bob]
    have h₀ := c₀.depth_toProto
    have h₁ := c₁.depth_toProto
    omega

/-- Convert any deterministic protocol of depth at most `d` into a `CanonProto X Y Z d`. -/
def protocolToCanon {X Y Z : Type*} :
    ∀ (p : Protocol X Y Z) {d : ℕ}, p.depth ≤ d → CanonProto X Y Z d
  | .output z, _, _ => .output z
  | .alice _ _ _, 0, hd => absurd hd (by simp)
  | .alice send p₀ p₁, _ + 1, hd =>
    .alice send (protocolToCanon p₀ (by simp at hd; omega))
      (protocolToCanon p₁ (by simp at hd; omega))
  | .bob _ _ _, 0, hd => absurd hd (by simp)
  | .bob send p₀ p₁, _ + 1, hd =>
    .bob send (protocolToCanon p₀ (by simp at hd; omega))
      (protocolToCanon p₁ (by simp at hd; omega))

theorem toProto_protocolToCanon {X Y Z : Type*} (p : Protocol X Y Z) :
    ∀ {d : ℕ} (hd : p.depth ≤ d), (protocolToCanon p hd).toProto = p := by
  induction p with
  | output z =>
    intro d _; rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro d hd
    cases d with
    | zero => simp at hd
    | succ d => simp only [protocolToCanon, CanonProto.toProto, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro d hd
    cases d with
    | zero => simp at hd
    | succ d => simp only [protocolToCanon, CanonProto.toProto, ih₀, ih₁]

private theorem finite_canonProto (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] :
    ∀ d : ℕ, Finite (CanonProto X Y Z d)
  | 0 => by
    refine Finite.of_surjective (fun z : Z => CanonProto.output (X := X) (Y := Y) (d := 0) z) ?_
    intro c
    cases c with
    | output z => exact ⟨z, rfl⟩
  | d + 1 => by
    have := finite_canonProto X Y Z d
    refine Finite.of_surjective
      (fun s : Z ⊕ ((X → Bool) × CanonProto X Y Z d × CanonProto X Y Z d) ⊕
          ((Y → Bool) × CanonProto X Y Z d × CanonProto X Y Z d) =>
        match s with
        | .inl z => CanonProto.output z
        | .inr (.inl (send, c₀, c₁)) => CanonProto.alice send c₀ c₁
        | .inr (.inr (send, c₀, c₁)) => CanonProto.bob send c₀ c₁) ?_
    intro c
    cases c with
    | output z => exact ⟨.inl z, rfl⟩
    | alice send c₀ c₁ => exact ⟨.inr (.inl (send, c₀, c₁)), rfl⟩
    | bob send c₀ c₁ => exact ⟨.inr (.inr (send, c₀, c₁)), rfl⟩

/-- The subtype of deterministic protocols of depth at most `d` is finite whenever `X, Y, Z` are
finite. -/
theorem finite_protoDepthLe (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] (d : ℕ) :
    Finite { p : Protocol X Y Z // p.depth ≤ d } := by
  have := finite_canonProto X Y Z d
  refine Finite.of_surjective
    (fun c : CanonProto X Y Z d => (⟨c.toProto, c.depth_toProto⟩ : { p // p.depth ≤ d })) ?_
  rintro ⟨p, hp⟩
  exact ⟨protocolToCanon p hp, Subtype.ext (toProto_protocolToCanon p hp)⟩

/-- The subtype of deterministic protocols of depth at most `d` and at most `r` rounds is finite. -/
theorem finite_protoDepthRoundsLe (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] (d r : ℕ) :
    Finite { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r } := by
  have := finite_protoDepthLe X Y Z d
  let e : { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r } ≃
      { q : { p : Protocol X Y Z // p.depth ≤ d } // protocolRounds q.1 ≤ r } :=
    { toFun := fun ⟨p, hp, hr⟩ => ⟨⟨p, hp⟩, hr⟩
      invFun := fun ⟨⟨p, hp⟩, hr⟩ => ⟨p, hp, hr⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ e.symm

/-- Restrict a `PublicCoin` supported on a subtype `{p // P p}` to a `PMF {p // P p}`. -/
@[expose] noncomputable def restrictPublicCoin {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p) : PMF { p : Protocol X Y Z // P p } :=
  ⟨fun q => π q.1, by
    have hsupp : Function.support (fun p => π p) ⊆ { p | P p } := by
      intro p hp
      exact hP p ((PMF.mem_support_iff π p).mpr hp)
    have htsum : ∑' q : { p : Protocol X Y Z // P p }, π q.1 = 1 := by
      change ∑' q : ({ p | P p } : Set _), π q.1 = 1
      rw [tsum_subtype_eq_of_support_subset hsupp, π.tsum_coe]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

theorem restrictPublicCoin_apply {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p) (q : { p : Protocol X Y Z // P p }) :
    restrictPublicCoin π hP q = π q.1 := rfl

/-- Embed a `PMF {p // P p}` back into `PublicCoin X Y Z`. -/
@[expose] noncomputable def embedPublicCoin {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (w : PMF { p : Protocol X Y Z // P p }) : PublicCoin X Y Z :=
  w.map Subtype.val

theorem embedPublicCoin_support {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (w : PMF { p : Protocol X Y Z // P p }) {p : Protocol X Y Z}
    (hp : p ∈ (embedPublicCoin w).support) : P p := by
  rw [embedPublicCoin, PMF.mem_support_map_iff] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact q.2

theorem errorProb_eq_sum_subtype {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (restrictPublicCoin π hP q).toReal *
          @ite _ (R x y (q.1.run x y)) (Classical.propDecidable _) (0 : ℝ) 1 := by
  classical
  let w := restrictPublicCoin π hP
  have hmap : w.map Subtype.val = π := by
    ext p
    rw [PMF.map_apply]
    by_cases hp : P p
    · rw [tsum_eq_single (⟨p, hp⟩ : { p // P p })]
      · simp [w, restrictPublicCoin_apply]
      · intro q hq
        have hne : p ≠ q.1 := fun h => hq (Subtype.ext h.symm)
        simp [hne]
    · have h0 : π p = 0 := (π.apply_eq_zero_iff p).mpr fun hmem => hp (hP p hmem)
      rw [h0]
      exact tsum_eq_zero_iff.mpr fun q => by
        have hne : p ≠ q.1 := fun h => hp (h ▸ q.2)
        simp [hne]
  conv_lhs => rw [← hmap]
  rw [PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map,
    PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hR : R x y (q.1.run x y) <;> simp [hR, w]

theorem protoSuccessAt_eq_sum_subtype {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p) (f : X → Y → Z) (x : X) (y : Y) :
    protoSuccessAt π f x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (restrictPublicCoin π hP q).toReal *
          @ite _ (f x y = q.1.run x y) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  rw [protoSuccessAt_eq_sub]
  rw [errorProb_eq_sum_subtype π hP]
  have h1 : (1 : ℝ) = ∑ q : { p : Protocol X Y Z // P p }, (restrictPublicCoin π hP q).toReal :=
    (PMF.sum_toReal (restrictPublicCoin π hP)).symm
  conv_lhs => arg 1; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : f x y = q.1.run x y <;> simp [h]

theorem protoAdvAt_eq_sum_subtype {X Y : Type*}
    {P : Protocol X Y Bool → Prop} [Fintype { p : Protocol X Y Bool // P p }]
    (π : PublicCoin X Y Bool) (hP : ∀ p ∈ π.support, P p) (f : X → Y → Bool) (x : X) (y : Y) :
    protoAdvAt π f x y =
      ∑ q : { p : Protocol X Y Bool // P p },
        (restrictPublicCoin π hP q).toReal * boolSign (xor (q.1.run x y) (f x y)) := by
  rw [protoAdvAt_eq_two_mul_success_sub_one, protoSuccessAt_eq_sum_subtype π hP, Finset.mul_sum]
  have h1 : (1 : ℝ) = ∑ q : { p : Protocol X Y Bool // P p }, (restrictPublicCoin π hP q).toReal :=
    (PMF.sum_toReal (restrictPublicCoin π hP)).symm
  conv_lhs => arg 2; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [boolSign_eq_two_mul_indicator_sub_one]
  by_cases h : q.1.run x y = f x y
  · rw [h]; simp; ring
  · have h' : ¬(f x y = q.1.run x y) := Ne.symm h
    simp only [h, h', ↓reduceIte]; ring

theorem protoAdvAt_pure {X Y : Type*} (p : Protocol X Y Bool) (f : X → Y → Bool) (x : X) (y : Y) :
    protoAdvAt (PMF.pure p) f x y = boolSign (xor (p.run x y) (f x y)) := by
  classical
  rw [protoAdvAt_eq_sub]
  rw [PublicCoin.errorProb_pure, boolSign_eq_two_mul_indicator_sub_one]
  by_cases h : p.run x y = f x y
  · rw [h]; simp; norm_num
  · have h' : ¬(f x y = p.run x y) := Ne.symm h
    simp only [h, h', ↓reduceIte]; norm_num

theorem protoSuccessAt_pure {X Y Z : Type*} (p : Protocol X Y Z) (f : X → Y → Z) (x : X) (y : Y) :
    protoSuccessAt (PMF.pure p) f x y =
      @ite _ (f x y = p.run x y) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  rw [protoSuccessAt_eq_sub]
  rw [PublicCoin.errorProb_pure]
  by_cases h : f x y = p.run x y <;> simp [h]

theorem protoAdvDist_pure {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Protocol X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    protoAdvDist (PMF.pure p) μ f =
      ∑ xy : X × Y, (μ xy).toReal * boolSign (xor (p.run xy.1 xy.2) (f xy.1 xy.2)) := by
  rw [protoAdvDist_eq_sum]
  exact Finset.sum_congr rfl fun xy _ => by rw [protoAdvAt_pure]

theorem protoAdvAt_embedPublicCoin {X Y : Type*}
    {P : Protocol X Y Bool → Prop} [Fintype { p : Protocol X Y Bool // P p }]
    (w : PMF { p : Protocol X Y Bool // P p }) (f : X → Y → Bool) (x : X) (y : Y) :
    protoAdvAt (embedPublicCoin w) f x y =
      ∑ q : { p : Protocol X Y Bool // P p },
        (w q).toReal * boolSign (xor (q.1.run x y) (f x y)) := by
  rw [protoAdvAt_eq_sum_subtype (embedPublicCoin w) (fun _ hp => embedPublicCoin_support w hp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  rw [restrictPublicCoin_apply, embedPublicCoin, PMF.map_apply_of_injective _ Subtype.val_injective]

theorem protoSuccessAt_embedPublicCoin {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (w : PMF { p : Protocol X Y Z // P p }) (f : X → Y → Z) (x : X) (y : Y) :
    protoSuccessAt (embedPublicCoin w) f x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (w q).toReal * @ite _ (f x y = q.1.run x y) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  rw [protoSuccessAt_eq_sum_subtype (embedPublicCoin w) (fun _ hp => embedPublicCoin_support w hp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  rw [restrictPublicCoin_apply, embedPublicCoin, PMF.map_apply_of_injective _ Subtype.val_injective]

theorem exists_det_proto_ge_advDist {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {C : ℝ} {f : X → Y → Bool}
    {π : PublicCoin X Y Bool} (hπ : PublicCoinHasCost π C) :
    ∃ p ∈ π.support, protoAdvDist π μ f ≤ protoAdvDist (PMF.pure p) μ f := by
  classical
  obtain ⟨p0, hp0⟩ := π.support_nonempty
  have hC0 : 0 ≤ C := (Nat.cast_nonneg p0.depth).trans (hπ p0 hp0)
  let d := ⌊C⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hC0).mpr (hπ p hp)
  have := finite_protoDepthLe X Y Bool d
  have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  have hsum : protoAdvDist π μ f =
      ∑ q : { p : Protocol X Y Bool // p.depth ≤ d },
        (w q).toReal * protoAdvDist (PMF.pure q.1) μ f := by
    simp_rw [protoAdvDist_eq_sum]
    simp_rw [protoAdvAt_eq_sum_subtype π hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun xy _ => ?_
    rw [protoAdvAt_pure]; dsimp only [w]; ring
  by_contra hlt
  push Not at hlt
  have hstrict : ∑ q : { p : Protocol X Y Bool // p.depth ≤ d },
      (w q).toReal * protoAdvDist (PMF.pure q.1) μ f <
      ∑ q : { p : Protocol X Y Bool // p.depth ≤ d }, (w q).toReal * protoAdvDist π μ f := by
    refine Finset.sum_lt_sum (fun q _ => ?_) ?_
    · by_cases hmem : q.1 ∈ π.support
      · exact mul_le_mul_of_nonneg_left (hlt q.1 hmem).le ENNReal.toReal_nonneg
      · have hw0 : (w q).toReal = 0 := by
          rw [restrictPublicCoin_apply, (π.apply_eq_zero_iff q.1).mpr hmem, ENNReal.toReal_zero]
        simp [hw0]
    · refine ⟨⟨p0, hP p0 hp0⟩, Finset.mem_univ _, ?_⟩
      have hw_pos : 0 < (w ⟨p0, hP p0 hp0⟩).toReal := by
        rw [restrictPublicCoin_apply]
        exact (pmf_toReal_pos_iff π p0).mpr hp0
      exact mul_lt_mul_of_pos_left (hlt p0 hp0) hw_pos
  rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul, ← hsum] at hstrict
  exact lt_irrefl _ hstrict

end CanonProto

/-! ### Yao's min-max principle via Farkas' lemma (`main.tex:195-199`) -/

section YaoMinMax

/-- Finite zero-sum matrix min-max theorem over `ℝ` proved algebraically from Farkas' lemma
(`Matrix.not_exists_mulVec_le_iff`). -/
theorem minmax_farkas {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (G : κ → ι → ℝ) :
    sSup { v : ℝ | ∃ w : PMF κ, ∀ i : ι, v ≤ ∑ c : κ, (w c).toReal * G c i } =
      sInf { u : ℝ | ∃ μ : PMF ι,
        u = sSup { v : ℝ | ∃ w : PMF κ,
          v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i } } := by
  classical
  let LHS_set : Set ℝ := { v : ℝ | ∃ w : PMF κ, ∀ i : ι, v ≤ ∑ c : κ, (w c).toReal * G c i }
  let valDist : PMF ι → ℝ := fun μ =>
    sSup { v : ℝ | ∃ w : PMF κ, v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i }
  let RHS_set : Set ℝ := { u : ℝ | ∃ μ : PMF ι, u = valDist μ }
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let B_hi : ℝ := Finset.univ.sup' ⟨(c₀, i₀), Finset.mem_univ _⟩ (fun ci : κ × ι => |G ci.1 ci.2|)
  have hG_abs : ∀ c i, |G c i| ≤ B_hi := fun c i =>
    Finset.le_sup' (f := fun ci : κ × ι => |G ci.1 ci.2|) (Finset.mem_univ (c, i))
  have hG_ub : ∀ c i, G c i ≤ B_hi := fun c i => (le_abs_self _).trans (hG_abs c i)
  have hG_lb : ∀ c i, -B_hi ≤ G c i := fun c i => neg_le_of_abs_le (hG_abs c i)
  have hLHS_ne : LHS_set.Nonempty := by
    refine ⟨-B_hi, PMF.pure c₀, fun i => ?_⟩
    rw [Finset.sum_eq_single c₀]
    · simpa using hG_lb c₀ i
    · intro c _ hc; simp [PMF.pure_apply_of_ne _ _ hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLHS_bdd : BddAbove LHS_set := by
    refine ⟨B_hi, ?_⟩
    rintro v ⟨w, hw⟩
    calc
      v ≤ ∑ c : κ, (w c).toReal * G c i₀ := hw i₀
      _ ≤ ∑ c : κ, (w c).toReal * B_hi :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hG_ub c i₀) ENNReal.toReal_nonneg
      _ = B_hi := by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul]
  have hvalDist_bdd : ∀ μ : PMF ι, BddAbove { v : ℝ | ∃ w : PMF κ,
      v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i } := fun μ => by
    refine ⟨B_hi, ?_⟩
    rintro v ⟨w, rfl⟩
    calc
      ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i
        ≤ ∑ i : ι, (μ i).toReal * B_hi :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (hG_ub c i) ENNReal.toReal_nonneg).trans
              (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul])))
            ENNReal.toReal_nonneg
      _ = B_hi := by rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
  have hRHS_ne : RHS_set.Nonempty := ⟨valDist (PMF.pure i₀), PMF.pure i₀, rfl⟩
  have hRHS_bdd : BddBelow RHS_set := by
    refine ⟨-B_hi, ?_⟩
    rintro u ⟨μ, rfl⟩
    have h1 : -B_hi ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (PMF.pure c₀ c).toReal * G c i := by
      calc
        -B_hi = ∑ i : ι, (μ i).toReal * (-B_hi) := by
          rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
        _ ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (PMF.pure c₀ c).toReal * G c i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [Finset.sum_eq_single c₀]
          · simpa using hG_lb c₀ i
          · intro c _ hc; simp [PMF.pure_apply_of_ne _ _ hc]
          · intro h; exact absurd (Finset.mem_univ _) h
    exact h1.trans (le_csSup (hvalDist_bdd μ) ⟨PMF.pure c₀, rfl⟩)
  apply le_antisymm
  · refine csSup_le hLHS_ne ?_
    rintro v ⟨w, hw⟩
    refine le_csInf hRHS_ne ?_
    rintro u ⟨μ, rfl⟩
    calc
      v = ∑ i : ι, (μ i).toReal * v := by rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
      _ ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) ENNReal.toReal_nonneg
      _ ≤ valDist μ := le_csSup (hvalDist_bdd μ) ⟨w, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := sSup LHS_set + ε
    have ht_gt : sSup LHS_set < t := by linarith
    let A : Matrix (ι ⊕ Unit ⊕ Unit ⊕ κ) κ ℝ := fun r c =>
      match r with
      | .inl i => -G c i
      | .inr (.inl ()) => 1
      | .inr (.inr (.inl ())) => -1
      | .inr (.inr (.inr c')) => if c' = c then -1 else 0
    let b : ι ⊕ Unit ⊕ Unit ⊕ κ → ℝ := fun r =>
      match r with
      | .inl _ => -t
      | .inr (.inl ()) => 1
      | .inr (.inr (.inl ())) => -1
      | .inr (.inr (.inr _)) => 0
    have hinfeas : ¬∃ x : κ → ℝ, A *ᵥ x ≤ b := by
      rintro ⟨x, hx⟩
      have hx_nn : ∀ c, 0 ≤ x c := fun c => by
        have h := hx (.inr (.inr (.inr c)))
        simp only [A, b, mulVec, dotProduct] at h
        rw [Finset.sum_eq_single c] at h
        · simp at h; linarith
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hx_sum_le : ∑ c : κ, x c ≤ 1 := by
        have h := hx (.inr (.inl ()))
        simpa [A, b, mulVec, dotProduct] using h
      have hx_sum_ge : 1 ≤ ∑ c : κ, x c := by
        have h := hx (.inr (.inr (.inl ())))
        simp only [A, b, mulVec, dotProduct, neg_mul, one_mul, Finset.sum_neg_distrib] at h
        linarith
      have hx_sum : ∑ c : κ, x c = 1 := le_antisymm hx_sum_le hx_sum_ge
      let w : PMF κ := PMF.ofFintype (fun c => ENNReal.ofReal (x c)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hx_nn c), hx_sum, ENNReal.ofReal_one])
      have hw_mem : t ∈ LHS_set := by
        refine ⟨w, fun i => ?_⟩
        have h := hx (.inl i)
        simp only [A, b, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at h
        have hw_eq : ∑ c : κ, (w c).toReal * G c i = ∑ c : κ, G c i * x c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hx_nn c), mul_comm]
        rw [hw_eq]; linarith
      have ht_le : t ≤ sSup LHS_set := le_csSup hLHS_bdd hw_mem
      linarith
    obtain ⟨y, hy_nn, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinfeas
    let α : ι → ℝ := fun i => y (.inl i)
    let s₁ : ℝ := y (.inr (.inl ()))
    let s₂ : ℝ := y (.inr (.inr (.inl ())))
    let u : κ → ℝ := fun c => y (.inr (.inr (.inr c)))
    have hα_nn : ∀ i, 0 ≤ α i := fun i => hy_nn (.inl i)
    have hu_nn : ∀ c, 0 ≤ u c := fun c => hy_nn (.inr (.inr (.inr c)))
    have hcol : ∀ c : κ, ∑ i : ι, α i * G c i ≤ s₁ - s₂ := fun c => by
      have h0 : (y ᵥ* A) c = 0 := congrFun hyA c
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A] at h0
      have hsum_u : (∑ c' : κ, y (.inr (.inr (.inr c'))) * (if c' = c then (-1 : ℝ) else 0)) =
          -u c := by
        rw [Finset.sum_eq_single c]
        · simp [u]
        · intro c' _ hc'; simp [hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_u] at h0
      have hneg : ∑ i : ι, y (.inl i) * -G c i = -(∑ i : ι, α i * G c i) := by
        simp [α, Finset.sum_neg_distrib]
      rw [hneg] at h0
      have hu := hu_nn c
      dsimp only [s₁, s₂]
      linarith
    have hdot : s₁ - s₂ < t * ∑ i : ι, α i := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b] at hyb
      have h0 : (∑ c : κ, y (.inr (.inr (.inr c))) * (0 : ℝ)) = 0 := by simp
      rw [h0, add_zero] at hyb
      have h1 : ∑ i : ι, y (.inl i) * -t = -(t * ∑ i : ι, α i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [α]; ring
      rw [h1] at hyb
      dsimp only [s₁, s₂]
      linarith
    have hS_pos : 0 < ∑ i : ι, α i := by
      have hS_nn : 0 ≤ ∑ i : ι, α i := Finset.sum_nonneg fun i _ => hα_nn i
      rcases lt_or_eq_of_le hS_nn with hpos | heq
      · exact hpos
      · exfalso
        have hα0 : ∀ i, α i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hα_nn j)).mp heq.symm i (Finset.mem_univ i)
        have hcol0 := hcol c₀
        simp only [hα0, zero_mul, Finset.sum_const_zero] at hcol0
        rw [← heq, mul_zero] at hdot
        linarith
    let S : ℝ := ∑ i : ι, α i
    let μ : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (α i / S)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hα_nn i) hS_pos.le),
        ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one])
    have hval_le : valDist μ ≤ t := by
      refine csSup_le ⟨_, PMF.pure c₀, rfl⟩ ?_
      rintro v ⟨w, rfl⟩
      rw [show (∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i) =
          ∑ c : κ, (w c).toReal * ∑ i : ι, (μ i).toReal * G c i by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring]
      calc
        ∑ c : κ, (w c).toReal * ∑ i : ι, (μ i).toReal * G c i
          ≤ ∑ c : κ, (w c).toReal * t := by
            refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hμ_eq : ∑ i : ι, (μ i).toReal * G c i = (∑ i : ι, α i * G c i) / S := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hα_nn i) hS_pos.le)]
              ring
            rw [hμ_eq, div_le_iff₀ hS_pos]
            linarith [hcol c]
        _ = t := by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul]
    exact (csInf_le hRHS_bdd ⟨μ, rfl⟩).trans hval_le

/-- **Yao's min-max identity for advantage (`main.tex:195`)**:
$\mathsf{adv}(C, f) = \inf_\mu \mathsf{adv}_\mu(C, f)$. -/
theorem yao_adv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (C : ℝ) (f : X → Y → Bool) :
    adv C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = advDist μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthLe X Y Bool d
    have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d }
    have : Nonempty { p : Protocol X Y Bool // p.depth ≤ d } := ⟨⟨Protocol.output false, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Bool,
        PublicCoinHasCost π C ↔ ∀ p ∈ π.support, p.depth ≤ d := fun π =>
      ⟨fun h p hp => (Nat.le_floor_iff hC).mpr (h p hp),
       fun h p hp => (Nat.le_floor_iff hC).mp (h p hp)⟩
    let G : { p : Protocol X Y Bool // p.depth ≤ d } → X × Y → ℝ :=
      fun c xy => boolSign (xor (c.1.run xy.1 xy.2) (f xy.1 xy.2))
    have hLHS : adv C f = sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d },
        ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      rw [adv_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← protoAdvAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]
        exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [protoAdvAt_embedPublicCoin w f x y]
        exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), advDist μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      rw [advDist_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        rw [protoAdvDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoAdvAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        rw [protoAdvDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoAdvAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]
    congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_adv : adv C f = 0 := by
      rw [adv_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
          ∀ x y, v ≤ protoAdvAt π f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), advDist μ C f = 0 := fun μ => by
      rw [advDist_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
          v = protoAdvDist π μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = advDist μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_adv, hset, csInf_singleton]

/-- **Yao's min-max identity for success probability (`main.tex:196`)**:
$\mathsf{suc}(C, f) = \inf_\mu \mathsf{suc}_\mu(C, f)$. -/
theorem yao_suc {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (C : ℝ) (f : X → Y → Z) :
    suc C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = sucDist μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthLe X Y Z d
    have := Fintype.ofFinite { p : Protocol X Y Z // p.depth ≤ d }
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    have : Nonempty { p : Protocol X Y Z // p.depth ≤ d } := ⟨⟨Protocol.output z₀, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Z,
        PublicCoinHasCost π C ↔ ∀ p ∈ π.support, p.depth ≤ d := fun π =>
      ⟨fun h p hp => (Nat.le_floor_iff hC).mpr (h p hp),
       fun h p hp => (Nat.le_floor_iff hC).mp (h p hp)⟩
    let G : { p : Protocol X Y Z // p.depth ≤ d } → X × Y → ℝ :=
      fun c xy => if f xy.1 xy.2 = c.1.run xy.1 xy.2 then 1 else 0
    have hLHS : suc C f = sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d },
        ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      rw [suc_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← protoSuccessAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]
        exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [protoSuccessAt_embedPublicCoin w f x y]
        exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), sucDist μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      rw [sucDist_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        rw [protoSuccessDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoSuccessAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        rw [protoSuccessDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoSuccessAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]
    congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_suc : suc C f = 0 := by
      rw [suc_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
          ∀ x y, v ≤ protoSuccessAt π f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), sucDist μ C f = 0 := fun μ => by
      rw [sucDist_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
          v = protoSuccessDist π μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = sucDist μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_suc, hset, csInf_singleton]

/-- **Yao's min-max identity for bounded-round advantage (`main.tex:197`)**:
$\mathsf{adv}^r(C, f) = \inf_\mu \mathsf{adv}^r_\mu(C, f)$. -/
theorem yao_advRounds {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : ℕ) (C : ℝ) (f : X → Y → Bool) :
    advRounds r C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = advDistRounds r μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthRoundsLe X Y Bool d r
    have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d ∧ protocolRounds p ≤ r }
    have : Nonempty { p : Protocol X Y Bool // p.depth ≤ d ∧ protocolRounds p ≤ r } :=
      ⟨⟨Protocol.output false, by simp, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Bool,
        PublicCoinHasCostRounds π C r ↔ ∀ p ∈ π.support, p.depth ≤ d ∧ protocolRounds p ≤ r :=
      fun π =>
        ⟨fun ⟨hc, hr⟩ p hp => ⟨(Nat.le_floor_iff hC).mpr (hc p hp), hr p hp⟩,
         fun h => ⟨fun p hp => (Nat.le_floor_iff hC).mp (h p hp).1, fun p hp => (h p hp).2⟩⟩
    let G : { p : Protocol X Y Bool // p.depth ≤ d ∧ protocolRounds p ≤ r } → X × Y → ℝ :=
      fun c xy => boolSign (xor (c.1.run xy.1 xy.2) (f xy.1 xy.2))
    have hLHS : advRounds r C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d ∧ protocolRounds p ≤ r },
          ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      rw [advRounds_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← protoAdvAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]
        exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [protoAdvAt_embedPublicCoin w f x y]
        exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), advDistRounds r μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d ∧ protocolRounds p ≤ r },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      rw [advDistRounds_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        rw [protoAdvDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoAdvAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        rw [protoAdvDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoAdvAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]
    congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_adv : advRounds r C f = 0 := by
      rw [advRounds_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
          ∀ x y, v ≤ protoAdvAt π f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), advDistRounds r μ C f = 0 := fun μ => by
      rw [advDistRounds_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
          v = protoAdvDist π μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = advDistRounds r μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_adv, hset, csInf_singleton]

/-- **Yao's min-max identity for bounded-round success probability (`main.tex:198`)**:
$\mathsf{suc}^r(C, f) = \inf_\mu \mathsf{suc}^r_\mu(C, f)$. -/
theorem yao_sucRounds {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (r : ℕ) (C : ℝ) (f : X → Y → Z) :
    sucRounds r C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = sucDistRounds r μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthRoundsLe X Y Z d r
    have := Fintype.ofFinite { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r }
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    have : Nonempty { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r } :=
      ⟨⟨Protocol.output z₀, by simp, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Z,
        PublicCoinHasCostRounds π C r ↔ ∀ p ∈ π.support, p.depth ≤ d ∧ protocolRounds p ≤ r :=
      fun π =>
        ⟨fun ⟨hc, hr⟩ p hp => ⟨(Nat.le_floor_iff hC).mpr (hc p hp), hr p hp⟩,
         fun h => ⟨fun p hp => (Nat.le_floor_iff hC).mp (h p hp).1, fun p hp => (h p hp).2⟩⟩
    let G : { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r } → X × Y → ℝ :=
      fun c xy => if f xy.1 xy.2 = c.1.run xy.1 xy.2 then 1 else 0
    have hLHS : sucRounds r C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r },
          ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      rw [sucRounds_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← protoSuccessAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]
        exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [protoSuccessAt_embedPublicCoin w f x y]
        exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), sucDistRounds r μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d ∧ protocolRounds p ≤ r },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      rw [sucDistRounds_eq_sSup]; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        rw [protoSuccessDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoSuccessAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        rw [protoSuccessDist_eq_sum]
        exact Finset.sum_congr rfl fun xy _ => by
          rw [protoSuccessAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]
    congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_suc : sucRounds r C f = 0 := by
      rw [sucRounds_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
          ∀ x y, v ≤ protoSuccessAt π f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), sucDistRounds r μ C f = 0 := fun μ => by
      rw [sucDistRounds_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
          v = protoSuccessDist π μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = sucDistRounds r μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_suc, hset, csInf_singleton]

end YaoMinMax

/-! ### Equivalence transport and player-swap symmetry -/

section Transport

theorem protocolRoundsAux_comap {X Y X' Y' Z : Type*} (a : X' → X) (b : Y' → Y)
    (p : Protocol X Y Z) :
    ∀ prev, protocolRoundsAux prev (p.comap a b) = protocolRoundsAux prev p := by
  induction p with
  | output _ => intro _; rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    intro prev
    cases prev with
    | none => simp [Protocol.comap, ih₀, ih₁]
    | some s => cases s <;> simp [Protocol.comap, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    intro prev
    cases prev with
    | none => simp [Protocol.comap, ih₀, ih₁]
    | some s => cases s <;> simp [Protocol.comap, ih₀, ih₁]

theorem protocolRounds_comap {X Y X' Y' Z : Type*} (a : X' → X) (b : Y' → Y)
    (p : Protocol X Y Z) : protocolRounds (p.comap a b) = protocolRounds p :=
  protocolRoundsAux_comap a b p none

theorem protocolRounds_swap {X Y Z : Type*} (p : Protocol X Y Z) :
    protocolRounds p.swap = protocolRounds p := by
  simpa [protocolRounds_eq_aux] using protocolRoundsAux_swap p none

theorem errorProb_map_comap {X Y X' Y' Z : Type*} (a : X' → X) (b : Y' → Y)
    (π : PublicCoin X Y Z) (R : X → Y → Z → Prop) (x' : X') (y' : Y') :
    PublicCoin.errorProb (π.map (Protocol.comap a b)) (fun u v z => R (a u) (b v) z) x' y' =
      π.errorProb R (a x') (b y') := by
  simp only [PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map]
  congr 2; ext p; simp [Set.mem_ofPred_eq, Protocol.run_comap]

theorem errorProb_map_swap {X Y Z : Type*} (π : PublicCoin X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    PublicCoin.errorProb (π.map Protocol.swap) (fun v u z => R u v z) y x = π.errorProb R x y := by
  simp only [PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map]
  congr 2; ext p; simp [Set.mem_ofPred_eq, Protocol.run_swap]

theorem advDist_equiv {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advDist (μ.map (Prod.map eX eY)) C (fun x' y' => f (eX.symm x') (eY.symm y')) =
      advDist μ C f := by
  let f' : X' → Y' → Bool := fun x' y' => f (eX.symm x') (eY.symm y')
  let μ' : PMF (X' × Y') := μ.map (Prod.map eX eY)
  have h1 : ∀ π : PublicCoin X Y Bool,
      protoAdvDist (π.map (Protocol.comap eX.symm eY.symm)) μ' f' = protoAdvDist π μ f :=
        fun π => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
    rw [← eXY.sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : μ' (eXY xy) = μ xy := by
      dsimp [μ', eXY]; exact PMF.map_apply_of_injective μ eXY.injective xy
    rw [hμ]
    have herr := errorProb_map_comap eX.symm eY.symm π (fun a b z => f a b = z) (eX xy.1) (eY xy.2)
    simpa [f', eXY] using congrArg (fun r => (μ xy).toReal * (1 - 2 * r)) herr
  have h2 : ∀ π' : PublicCoin X' Y' Bool,
      protoAdvDist (π'.map (Protocol.comap eX eY)) μ f = protoAdvDist π' μ' f' := fun π' => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
    rw [← eXY.sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : μ' (eXY xy) = μ xy := by
      dsimp [μ', eXY]; exact PMF.map_apply_of_injective μ eXY.injective xy
    rw [hμ]
    have herr := errorProb_map_comap eX eY π' (fun a b z => f' a b = z) xy.1 xy.2
    simpa [f', eXY] using congrArg (fun r => (μ xy).toReal * (1 - 2 * r)) herr
  rw [advDist_eq_sSup]; congr 1; ext v; constructor
  · rintro ⟨π', hπ', rfl⟩
    refine ⟨π'.map (Protocol.comap eX eY), ?_, (h2 π').symm⟩
    intro p hp; rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨p', hp', rfl⟩; simpa using hπ' p' hp'
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨π.map (Protocol.comap eX.symm eY.symm), ?_, (h1 π).symm⟩
    intro p hp; rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨p', hp', rfl⟩; simpa using hπ p' hp'

theorem advDistRounds_equiv {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advDistRounds r (μ.map (Prod.map eX eY)) C (fun x' y' => f (eX.symm x') (eY.symm y')) =
      advDistRounds r μ C f := by
  let f' : X' → Y' → Bool := fun x' y' => f (eX.symm x') (eY.symm y')
  let μ' : PMF (X' × Y') := μ.map (Prod.map eX eY)
  have h1 : ∀ π : PublicCoin X Y Bool,
      protoAdvDist (π.map (Protocol.comap eX.symm eY.symm)) μ' f' = protoAdvDist π μ f :=
        fun π => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
    rw [← eXY.sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : μ' (eXY xy) = μ xy := by
      dsimp [μ', eXY]; exact PMF.map_apply_of_injective μ eXY.injective xy
    rw [hμ]
    have herr := errorProb_map_comap eX.symm eY.symm π (fun a b z => f a b = z) (eX xy.1) (eY xy.2)
    simpa [f', eXY] using congrArg (fun r => (μ xy).toReal * (1 - 2 * r)) herr
  have h2 : ∀ π' : PublicCoin X' Y' Bool,
      protoAdvDist (π'.map (Protocol.comap eX eY)) μ f = protoAdvDist π' μ' f' := fun π' => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
    rw [← eXY.sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : μ' (eXY xy) = μ xy := by
      dsimp [μ', eXY]; exact PMF.map_apply_of_injective μ eXY.injective xy
    rw [hμ]
    have herr := errorProb_map_comap eX eY π' (fun a b z => f' a b = z) xy.1 xy.2
    simpa [f', eXY] using congrArg (fun r => (μ xy).toReal * (1 - 2 * r)) herr
  rw [advDistRounds_eq_sSup]; congr 1; ext v; constructor
  · rintro ⟨π', ⟨hc', hr'⟩, rfl⟩
    refine ⟨π'.map (Protocol.comap eX eY), ⟨?_, ?_⟩, (h2 π').symm⟩
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; simpa using hc' p' hp'
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; rw [protocolRounds_comap]; exact hr' p' hp'
  · rintro ⟨π, ⟨hc, hr⟩, rfl⟩
    refine ⟨π.map (Protocol.comap eX.symm eY.symm), ⟨?_, ?_⟩, (h1 π).symm⟩
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; simpa using hc p' hp'
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; rw [protocolRounds_comap]; exact hr p' hp'

theorem advDistRounds_swap {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advDistRounds r (μ.map Prod.swap) C (fun y x => f x y) = advDistRounds r μ C f := by
  have h1 : ∀ π : PublicCoin X Y Bool,
      protoAdvDist (π.map Protocol.swap) (μ.map Prod.swap) (fun y x => f x y) =
        protoAdvDist π μ f := fun π => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    rw [← (Equiv.prodComm X Y).sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : (μ.map Prod.swap) (xy.2, xy.1) = μ xy :=
      PMF.map_apply_of_injective μ (Equiv.prodComm X Y).injective xy
    rw [Equiv.prodComm_apply, Prod.swap_prod_mk, hμ]
    have herr := errorProb_map_swap π (fun a b z => f a b = z) xy.1 xy.2
    simpa using congrArg (fun t => (μ xy).toReal * (1 - 2 * t)) herr
  have h2 : ∀ π' : PublicCoin Y X Bool,
      protoAdvDist (π'.map Protocol.swap) μ f =
        protoAdvDist π' (μ.map Prod.swap) (fun y x => f x y) := fun π' => by
    simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
    rw [← (Equiv.prodComm X Y).sum_comp]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hμ : (μ.map Prod.swap) (xy.2, xy.1) = μ xy :=
      PMF.map_apply_of_injective μ (Equiv.prodComm X Y).injective xy
    rw [Equiv.prodComm_apply, Prod.swap_prod_mk, hμ]
    have herr := errorProb_map_swap π' (fun a b z => f b a = z) xy.2 xy.1
    simpa using congrArg (fun t => (μ xy).toReal * (1 - 2 * t)) herr
  rw [advDistRounds_eq_sSup]; congr 1; ext v; constructor
  · rintro ⟨π', ⟨hc', hr'⟩, rfl⟩
    refine ⟨π'.map Protocol.swap, ⟨?_, ?_⟩, (h2 π').symm⟩
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; simpa using hc' p' hp'
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; rw [protocolRounds_swap]; exact hr' p' hp'
  · rintro ⟨π, ⟨hc, hr⟩, rfl⟩
    refine ⟨π.map Protocol.swap, ⟨?_, ?_⟩, (h1 π).symm⟩
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; simpa using hc p' hp'
    · intro p hp; rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩; rw [protocolRounds_swap]; exact hr p' hp'

theorem isProductDist_map_equiv {X Y X' Y' : Type*} (eX : X ≃ X') (eY : Y ≃ Y')
    {μ : PMF (X × Y)} (hμ : IsProductDist μ) :
    IsProductDist (μ.map (Prod.map eX eY)) := by
  intro x' y'
  let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
  have h0 : μ.map (Prod.map eX eY) (x', y') = μ (eX.symm x', eY.symm y') := by
    have : (x', y') = eXY (eX.symm x', eY.symm y') := by simp [eXY]
    rw [this]; exact PMF.map_apply_of_injective μ eXY.injective _
  have h1 : (μ.map (Prod.map eX eY)).map Prod.fst x' = μ.map Prod.fst (eX.symm x') := by
    rw [PMF.map_comp]
    have hcomp : Prod.fst ∘ Prod.map (eX : X → X') (eY : Y → Y') = (eX : X → X') ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp]
    conv_lhs => rw [← eX.apply_symm_apply x']
    exact PMF.map_apply_of_injective _ eX.injective _
  have h2 : (μ.map (Prod.map eX eY)).map Prod.snd y' = μ.map Prod.snd (eY.symm y') := by
    rw [PMF.map_comp]
    have hcomp : Prod.snd ∘ Prod.map (eX : X → X') (eY : Y → Y') = (eY : Y → Y') ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp]
    conv_lhs => rw [← eY.apply_symm_apply y']
    exact PMF.map_apply_of_injective _ eY.injective _
  rw [h0, h1, h2, hμ]

theorem prodDistPow_map_equiv {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (eX : X ≃ X') (eY : Y ≃ Y') (μ : PMF (X × Y)) (n : ℕ) :
    (prodDistPow μ n).map
      (Prod.map (Equiv.arrowCongr (Equiv.refl (Fin n)) eX)
        (Equiv.arrowCongr (Equiv.refl (Fin n)) eY)) =
      prodDistPow (μ.map (Prod.map eX eY)) n := by
  let eXn : (Fin n → X) ≃ (Fin n → X') := Equiv.arrowCongr (Equiv.refl (Fin n)) eX
  let eYn : (Fin n → Y) ≃ (Fin n → Y') := Equiv.arrowCongr (Equiv.refl (Fin n)) eY
  let eXY : X × Y ≃ X' × Y' := Equiv.prodCongr eX eY
  ext ⟨x', y'⟩
  have heq : (x', y') = (Equiv.prodCongr eXn eYn) (eXn.symm x', eYn.symm y') := by simp
  conv_lhs => rw [heq]
  have h1 : (prodDistPow μ n).map (Equiv.prodCongr eXn eYn)
      ((Equiv.prodCongr eXn eYn) (eXn.symm x', eYn.symm y')) =
      prodDistPow μ n (eXn.symm x', eYn.symm y') :=
    PMF.map_apply_of_injective _ (Equiv.prodCongr eXn eYn).injective _
  change (prodDistPow μ n).map (Equiv.prodCongr eXn eYn) _ = _
  rw [h1, prodDistPow_apply, prodDistPow_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpt : (x' i, y' i) = eXY (eX.symm (x' i), eY.symm (y' i)) := by simp [eXY]
  conv_rhs => rw [hpt]
  exact (PMF.map_apply_of_injective μ eXY.injective _).symm

theorem prodDistPow_swap {X Y : Type*} [Fintype X] [Fintype Y] (μ : PMF (X × Y)) (n : ℕ) :
    (prodDistPow μ n).map Prod.swap = prodDistPow (μ.map Prod.swap) n := by
  ext ⟨y, x⟩
  have h1 : (prodDistPow μ n).map Prod.swap (y, x) = prodDistPow μ n (x, y) :=
    PMF.map_apply_of_injective _ (Equiv.prodComm _ _).injective (x, y)
  rw [h1, prodDistPow_apply, prodDistPow_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (PMF.map_apply_of_injective μ (Equiv.prodComm _ _).injective (x i, y i)).symm

end Transport

end Papers.arxiv_2312_03076
