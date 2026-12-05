module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.CausalSpace
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Statistics.Causal.PotentialOutcome

/-!
# Core Paper-Specific Definitions for `arXiv:2305.17139v1`

This module defines the paper-specific structures and predicates for Park, Buchholz, Schölkopf, and
Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), built directly on
the canonical shared carriers `ProbabilityTheory.CausalSpace` and `MeasureTheory.cylinderEvents`
from `PaperLib.Statistics.Causal.CausalSpace`, `Digraph` from
`PaperLib.Combinatorics.Digraph.Acyclic`, and `ProbabilityTheory.realizedOutcome`,
`avgTreatmentEffect`, and `condAvgTreatmentEffect` from
`PaperLib.Statistics.Causal.PotentialOutcome`.

## Main declarations

- `Papers.arxiv_2305_17139.isFiniteCylinderOn`, `Papers.arxiv_2305_17139.projSU`
- `Papers.arxiv_2305_17139.SubCausalMechanism`
- `Papers.arxiv_2305_17139.HasCausalEffectOnEvent`, `Papers.arxiv_2305_17139.HasCausalEffect`
- `Papers.arxiv_2305_17139.IsTrivialCausalKernel`
- `Papers.arxiv_2305_17139.HasNoCausalEffectGivenEvent` (active, dormant, and $\sigma$-algebra)
- `Papers.arxiv_2305_17139.RespectsTime`
- `Papers.arxiv_2305_17139.CounterfactualCausalSpace`
- `Papers.arxiv_2305_17139.AcyclicSCM`
- `Papers.arxiv_2305_17139.POFiber`, `Papers.arxiv_2305_17139.PotentialOutcomesModel`
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Cylinder Rectangles and Subspace Projections -/

section ProductSubspaces

variable {T : Type*} (E : T → Type*) [∀ t, MeasurableSpace (E t)]

/-- Predicate for a finite-support measurable cylinder rectangle $\prod_{t \in T} A_t$ whose
non-trivial factors lie in `S`. -/
def isFiniteCylinderOn (S : Set T) (R : Set (∀ t, E t)) : Prop :=
  ∃ (I : Finset T) (A : ∀ t, Set (E t)),
    (I : Set T) ⊆ S ∧ (∀ t ∈ I, MeasurableSet (A t)) ∧ (∀ t ∉ I, A t = univ) ∧ R = univ.pi A

theorem isFiniteCylinderOn_def (S : Set T) (R : Set (∀ t, E t)) :
    isFiniteCylinderOn E S R =
      ∃ (I : Finset T) (A : ∀ t, Set (E t)),
        (I : Set T) ⊆ S ∧ (∀ t ∈ I, MeasurableSet (A t)) ∧ (∀ t ∉ I, A t = univ) ∧
          R = univ.pi A := by rfl

/-- Natural projection $\pi_{SU} : \Omega_S \to \Omega_U$ for $U \subseteq S \subseteq T$. -/
def projSU {E : T → Type*} {S U : Set T} (hUS : U ⊆ S) (ω : ∀ s : ↑S, E s) : ∀ u : ↑U, E u :=
  fun (u : ↑U) ↦ ω ⟨u.1, hUS u.2⟩

theorem projSU_def {E : T → Type*} {S U : Set T} (hUS : U ⊆ S) (ω : ∀ s : ↑S, E s) :
    projSU hUS ω = fun (u : ↑U) ↦ ω ⟨u.1, hUS u.2⟩ := by rfl

@[simp, grind =]
theorem projSU_apply {E : T → Type*} {S U : Set T} (hUS : U ⊆ S) (ω : ∀ s : ↑S, E s) (u : ↑U) :
    projSU hUS ω u = ω ⟨u.1, hUS u.2⟩ := by rfl

@[simp]
theorem projSU_refl {E : T → Type*} (S : Set T) (ω : ∀ s : ↑S, E s) :
    projSU (Subset.rfl : S ⊆ S) ω = ω := by rfl

@[simp]
theorem projSU_comp {E : T → Type*} {S U V : Set T} (hVU : V ⊆ U) (hUS : U ⊆ S)
    (ω : ∀ s : ↑S, E s) :
    projSU hVU (projSU hUS ω) = projSU (hVU.trans hUS) ω := by rfl

@[simp]
theorem projSU_domRestrict {E : T → Type*} {S U : Set T} (hUS : U ⊆ S) (ω : ∀ t, E t) :
    projSU hUS (S.domRestrict ω) = U.domRestrict ω := by rfl

end ProductSubspaces

/-! ### 2. Internal Causal Mechanisms on Subspaces (Definition 2.3) -/

/-- An internal **causal mechanism** $\mathbb{L} = \{L_V : V \in \mathscr{P}(U)\}$ on the
sub-$\sigma$-algebra $(\Omega, \mathscr{H}_U, \mathbb{Q})$, consisting of Markov kernels $L_V$ from
$(\Omega, \mathscr{H}_V)$ into $(\Omega, \mathscr{H}_U)$ for $V \subseteq U$ satisfying trivial
intervention with respect to $\mathbb{Q}$ and interventional determinism. -/
@[ext]
structure SubCausalMechanism {T : Type*} (E : T → Type*) [∀ t, MeasurableSpace (E t)]
    (U : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents U)) where
  /-- For each $V \subseteq U$, the internal causal kernel $L_V$ from $(\Omega, \mathscr{H}_V)$
  into $(\Omega, \mathscr{H}_U)$. -/
  L : ∀ (V : Set T), V ⊆ U → Kernel[cylinderEvents V, cylinderEvents U] (∀ t, E t) (∀ t, E t)
  /-- Every internal causal kernel $L_V$ is a Markov kernel. -/
  isMarkovKernel_L : ∀ (V : Set T) (hV : V ⊆ U), IsMarkovKernel (L V hV) := by infer_instance
  /-- Trivial intervention on $\mathscr{H}_U$: $L_\emptyset(\omega, A) = \mathbb{Q}(A)$ for
  $A \in \mathscr{H}_U$. -/
  apply_empty : ∀ (ω : ∀ t, E t) {A : Set (∀ t, E t)},
    MeasurableSet[cylinderEvents U] A → L ∅ (empty_subset U) ω A = Q A
  /-- Interventional determinism on $\mathscr{H}_V$:
  $L_V(\omega, A \cap B) = 1_A(\omega) L_V(\omega, B)$ for $A \in \mathscr{H}_V$ and
  $B \in \mathscr{H}_U$. -/
  apply_inter : ∀ (V : Set T) (hV : V ⊆ U) (ω : ∀ t, E t) {A B : Set (∀ t, E t)},
    MeasurableSet[cylinderEvents V] A → MeasurableSet[cylinderEvents U] B →
    L V hV ω (A ∩ B) = A.indicator 1 ω * L V hV ω B

instance instIsMarkovKernelSubCausalMechanismL {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] {U : Set T} {Q : @Measure (∀ t, E t) (cylinderEvents U)}
    (L : SubCausalMechanism E U Q) (V : Set T) (hV : V ⊆ U) : IsMarkovKernel (L.L V hV) :=
  L.isMarkovKernel_L V hV

/-! ### 3. Paper-Specific Causal Effect & Time-Respecting Predicates (App. B & Def. 4.3) -/

section CausalPredicates

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- $\mathscr{H}_U$ has a **causal effect** on an event $A$ if it has either an active or a dormant
causal effect on $A$. -/
def HasCausalEffectOnEvent (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) : Prop :=
  C.HasActiveCausalEffect U A ∨ C.HasDormantCausalEffect U A

theorem hasCausalEffectOnEvent_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    HasCausalEffectOnEvent C U A = (C.HasActiveCausalEffect U A ∨ C.HasDormantCausalEffect U A) :=
  by rfl

/-- $\mathscr{H}_U$ has a **causal effect** on a sub-$\sigma$-algebra $\mathscr{F}$ if it has
either an active or a dormant causal effect on $\mathscr{F}$. -/
def HasCausalEffect (C : CausalSpace E) (U : Set T) (mF : MeasurableSpace (∀ t, E t)) : Prop :=
  C.HasActiveCausalEffectSigma U mF ∨ C.HasDormantCausalEffectSigma U mF

theorem hasCausalEffect_def (C : CausalSpace E) (U : Set T) (mF : MeasurableSpace (∀ t, E t)) :
    HasCausalEffect C U mF =
      (C.HasActiveCausalEffectSigma U mF ∨ C.HasDormantCausalEffectSigma U mF) := by rfl

/-- The causal kernel $K_U$ is **trivial** if $\mathscr{H}_U$ has no causal effect on
$\mathscr{H}_{T \setminus U}$ (Definition B.3). -/
def IsTrivialCausalKernel (C : CausalSpace E) (U : Set T) : Prop :=
  C.HasNoCausalEffectSigma U (cylinderEvents (univ \ U))

theorem isTrivialCausalKernel_def (C : CausalSpace E) (U : Set T) :
    IsTrivialCausalKernel C U = C.HasNoCausalEffectSigma U (cylinderEvents (univ \ U)) := by rfl

@[simp, grind =]
theorem isTrivialCausalKernel_iff (C : CausalSpace E) {U : Set T} :
    IsTrivialCausalKernel C U ↔ C.HasNoCausalEffectSigma U (cylinderEvents (univ \ U)) := by rfl

/-- $\mathscr{H}_U$ has **no causal effect on $A$ given $\mathscr{H}_V$** (Definition B.4(i)):
$K_{S \cup V}(\omega, A) = K_{(S \cup V) \setminus (U \setminus V)}(\omega, A)$ for all
$S \subseteq T$ and $\omega \in \Omega$. -/
def HasNoCausalEffectGivenEvent (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) : Prop :=
  ∀ (S : Set T) (ω : ∀ t, E t), C.kernel (S ∪ V) ω A = C.kernel ((S ∪ V) \ (U \ V)) ω A

theorem hasNoCausalEffectGivenEvent_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) :
    HasNoCausalEffectGivenEvent C U A V =
      (∀ (S : Set T) (ω : ∀ t, E t), C.kernel (S ∪ V) ω A = C.kernel ((S ∪ V) \ (U \ V)) ω A) :=
  by rfl

@[grind =]
theorem hasNoCausalEffectGivenEvent_iff (C : CausalSpace E) {U : Set T} {A : Set (∀ t, E t)}
    {V : Set T} :
    HasNoCausalEffectGivenEvent C U A V ↔
      ∀ (S : Set T) (ω : ∀ t, E t), C.kernel (S ∪ V) ω A = C.kernel ((S ∪ V) \ (U \ V)) ω A :=
  by rfl

/-- $\mathscr{H}_U$ has **no causal effect on $\mathscr{F}$ given $\mathscr{H}_V$**
(Definition B.4(i)). -/
def HasNoCausalEffectGiven (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → HasNoCausalEffectGivenEvent C U A V

theorem hasNoCausalEffectGiven_def (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) :
    HasNoCausalEffectGiven C U mF V =
      (∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → HasNoCausalEffectGivenEvent C U A V) := by rfl

@[grind =]
theorem hasNoCausalEffectGiven_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} {V : Set T} :
    HasNoCausalEffectGiven C U mF V ↔
      ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → HasNoCausalEffectGivenEvent C U A V := by rfl

/-- $\mathscr{H}_U$ has an **active causal effect on $A$ given $\mathscr{H}_V$**
(Definition B.4(ii)): there exists $\omega$ with $K_{U \cup V}(\omega, A) \neq K_V(\omega, A)$. -/
def HasActiveCausalEffectGivenEvent (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) : Prop :=
  ∃ ω : ∀ t, E t, C.kernel (U ∪ V) ω A ≠ C.kernel V ω A

theorem hasActiveCausalEffectGivenEvent_def (C : CausalSpace E) (U : Set T)
    (A : Set (∀ t, E t)) (V : Set T) :
    HasActiveCausalEffectGivenEvent C U A V =
      (∃ ω : ∀ t, E t, C.kernel (U ∪ V) ω A ≠ C.kernel V ω A) := by rfl

@[simp, grind =]
theorem hasActiveCausalEffectGivenEvent_iff (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} {V : Set T} :
    HasActiveCausalEffectGivenEvent C U A V ↔
      ∃ ω : ∀ t, E t, C.kernel (U ∪ V) ω A ≠ C.kernel V ω A := by rfl

/-- $\mathscr{H}_U$ has an **active causal effect on $\mathscr{F}$ given $\mathscr{H}_V$**
(Definition B.4(ii)). -/
def HasActiveCausalEffectGiven (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) : Prop :=
  ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ HasActiveCausalEffectGivenEvent C U A V

theorem hasActiveCausalEffectGiven_def (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) :
    HasActiveCausalEffectGiven C U mF V =
      (∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ HasActiveCausalEffectGivenEvent C U A V) :=
  by rfl

@[simp, grind =]
theorem hasActiveCausalEffectGiven_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} {V : Set T} :
    HasActiveCausalEffectGiven C U mF V ↔
      ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ HasActiveCausalEffectGivenEvent C U A V := by rfl

/-- $\mathscr{H}_U$ has a **dormant causal effect on $A$ given $\mathscr{H}_V$**
(Definition B.4(iii)). -/
def HasDormantCausalEffectGivenEvent (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) : Prop :=
  ¬ HasNoCausalEffectGivenEvent C U A V ∧ ¬ HasActiveCausalEffectGivenEvent C U A V

theorem hasDormantCausalEffectGivenEvent_def (C : CausalSpace E) (U : Set T)
    (A : Set (∀ t, E t)) (V : Set T) :
    HasDormantCausalEffectGivenEvent C U A V =
      (¬ HasNoCausalEffectGivenEvent C U A V ∧ ¬ HasActiveCausalEffectGivenEvent C U A V) := by rfl

/-- $\mathscr{H}_U$ has a **dormant causal effect on $\mathscr{F}$ given $\mathscr{H}_V$**
(Definition B.4(iii)). -/
def HasDormantCausalEffectGiven (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) : Prop :=
  ¬ HasActiveCausalEffectGiven C U mF V ∧
    ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ HasDormantCausalEffectGivenEvent C U A V

theorem hasDormantCausalEffectGiven_def (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) :
    HasDormantCausalEffectGiven C U mF V =
      (¬ HasActiveCausalEffectGiven C U mF V ∧
        ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ HasDormantCausalEffectGivenEvent C U A V) :=
  by rfl

/-- $\mathscr{H}_U$ has a **causal effect on $A$ given $\mathscr{H}_V$** (Definition B.4). -/
def HasCausalEffectGivenEvent (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) : Prop :=
  HasActiveCausalEffectGivenEvent C U A V ∨ HasDormantCausalEffectGivenEvent C U A V

theorem hasCausalEffectGivenEvent_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t))
    (V : Set T) :
    HasCausalEffectGivenEvent C U A V =
      (HasActiveCausalEffectGivenEvent C U A V ∨ HasDormantCausalEffectGivenEvent C U A V) := by rfl

/-- $\mathscr{H}_U$ has a **causal effect on $\mathscr{F}$ given $\mathscr{H}_V$**
(Definition B.4). -/
def HasCausalEffectGiven (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) : Prop :=
  HasActiveCausalEffectGiven C U mF V ∨ HasDormantCausalEffectGiven C U mF V

theorem hasCausalEffectGiven_def (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (V : Set T) :
    HasCausalEffectGiven C U mF V =
      (HasActiveCausalEffectGiven C U mF V ∨ HasDormantCausalEffectGiven C U mF V) := by rfl

/-- A causal space indexed by $T = W \times \tilde{T}$ with totally ordered time set $W$ **respects
time** if for all $w_1 < w_2$ in $W$, $\mathscr{H}_{\{w_2\} \times \tilde{T}}$ has no causal effect
on $\mathscr{H}_{\{w_1\} \times \tilde{T}}$ (Definition 4.3). -/
def RespectsTime {W T' : Type*} [LinearOrder W] {E : W × T' → Type*}
    [∀ t, MeasurableSpace (E t)] (C : CausalSpace E) : Prop :=
  ∀ ⦃w₁ w₂ : W⦄, w₁ < w₂ →
    C.HasNoCausalEffectSigma ({w₂} ×ˢ univ) (cylinderEvents ({w₁} ×ˢ univ))

theorem respectsTime_def {W T' : Type*} [LinearOrder W] {E : W × T' → Type*}
    [∀ t, MeasurableSpace (E t)] (C : CausalSpace E) :
    RespectsTime C =
      (∀ ⦃w₁ w₂ : W⦄, w₁ < w₂ →
        C.HasNoCausalEffectSigma ({w₂} ×ˢ univ) (cylinderEvents ({w₁} ×ˢ univ))) := by rfl

@[simp, grind =]
theorem respectsTime_iff {W T' : Type*} [LinearOrder W] {E : W × T' → Type*}
    [∀ t, MeasurableSpace (E t)] {C : CausalSpace E} :
    RespectsTime C ↔
      ∀ ⦃w₁ w₂ : W⦄, w₁ < w₂ →
        C.HasNoCausalEffectSigma ({w₂} ×ˢ univ) (cylinderEvents ({w₁} ×ˢ univ)) := by rfl

end CausalPredicates

/-! ### 4. Interventional Counterfactual Causal Spaces (Appendix E, Definition E.1) -/

/-- An **interventional counterfactual causal space** over an indexed family of measurable spaces
$(E_t)_{t \in T}$, equipping a probability space $(\Omega, \mathscr{H}, \mathbb{P})$ with
three-argument counterfactual causal kernels $K_{S, \mathscr{F}}(\omega, \eta, \cdot)$. -/
structure CounterfactualCausalSpace {T : Type*} (E : T → Type*)
    [∀ t, MeasurableSpace (E t)] where
  /-- Observational probability measure $\mathbb{P}$ on $\Omega = \prod_{t \in T} E_t$. -/
  P : Measure (∀ t, E t)
  /-- $\mathbb{P}$ is a probability measure. -/
  isProbabilityMeasure_P : IsProbabilityMeasure P := by infer_instance
  /-- Counterfactual causal kernel $K_{S, \mathscr{F}}(\omega, \eta, \cdot)$. -/
  K : Set T → ∀ (mF : MeasurableSpace (∀ t, E t)),
    mF ≤ MeasurableSpace.pi → (∀ t, E t) → (∀ t, E t) → @Measure (∀ t, E t) MeasurableSpace.pi
  /-- Axiom (iii): $K_{S, \mathscr{F}}(\omega, \eta, \cdot)$ is a probability measure. -/
  isProbabilityMeasure_K :
    ∀ (S : Set T) (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi)
      (ω η : ∀ t, E t),
      @IsProbabilityMeasure (∀ t, E t) MeasurableSpace.pi (K S mF hmF ω η) := by infer_instance
  /-- Axiom (i): $\omega \mapsto K_{S, \mathscr{F}}(\omega, \eta, A)$ is
  $\mathscr{H}_S$-measurable. -/
  measurable_fst :
    ∀ (S : Set T) (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi)
      (η : ∀ t, E t) {A : Set (∀ t, E t)},
      MeasurableSet[MeasurableSpace.pi] A →
        Measurable[cylinderEvents S] (fun ω ↦ K S mF hmF ω η A)
  /-- Axiom (ii): $\eta \mapsto K_{S, \mathscr{F}}(\omega, \eta, A)$ is $\mathscr{F}$-measurable. -/
  measurable_snd :
    ∀ (S : Set T) (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi)
      (ω : ∀ t, E t) {A : Set (∀ t, E t)},
      MeasurableSet[MeasurableSpace.pi] A → Measurable[mF] (fun η ↦ K S mF hmF ω η A)
  /-- Axiom (iv): $K_{\emptyset, \mathscr{F}}(\omega, \cdot, A)$ is a $\mathbb{P}$-a.e. version of
  $\mathbb{P}_{\mathscr{F}}(A)$. -/
  apply_empty :
    ∀ (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi) (ω : ∀ t, E t)
      {A : Set (∀ t, E t)},
      MeasurableSet[MeasurableSpace.pi] A →
        (fun η ↦ (K ∅ mF hmF ω η).real A) =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | mF]
  /-- Axiom (v): interventional determinism on $\mathscr{H}_S$. -/
  apply_inter :
    ∀ (S : Set T) (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi)
      (ω η : ∀ t, E t) {A B : Set (∀ t, E t)},
      MeasurableSet[cylinderEvents S] A → MeasurableSet[MeasurableSpace.pi] B →
      K S mF hmF ω η (A ∩ B) = A.indicator 1 ω * K S mF hmF ω η B
  /-- Axiom (vi): tower law across $\mathscr{F} \le \mathscr{G} \le \mathscr{H}$. -/
  condExp_K_eq :
    ∀ (S : Set T) {mF mG : MeasurableSpace (∀ t, E t)} (hmFG : mF ≤ mG)
      (hmG : mG ≤ MeasurableSpace.pi) (ω : ∀ t, E t) {A : Set (∀ t, E t)},
      MeasurableSet[MeasurableSpace.pi] A →
      P[fun η ↦ (K S mG hmG ω η).real A | mF] =ᵐ[P]
        fun η ↦ (K S mF (hmFG.trans hmG) ω η).real A

instance instIsProbabilityMeasureCounterfactualP {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (CC : CounterfactualCausalSpace E) :
    IsProbabilityMeasure CC.P :=
  CC.isProbabilityMeasure_P

instance instIsProbabilityMeasureCounterfactualK {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (CC : CounterfactualCausalSpace E) (S : Set T)
    (mF : MeasurableSpace (∀ t, E t)) (hmF : mF ≤ MeasurableSpace.pi) (ω η : ∀ t, E t) :
    @IsProbabilityMeasure (∀ t, E t) MeasurableSpace.pi (CC.K S mF hmF ω η) :=
  CC.isProbabilityMeasure_K S mF hmF ω η

/-! ### 5. Acyclic Structural Causal Models & Potential Outcomes (Section 3) -/

/-- An **acyclic structural causal model** on `d` endogenous variables `(E j)` and exogenous noise
variables `(N j)` with acyclic parent graph `G : Digraph (Fin d)`, jointly independent noise
probability distribution, and jointly measurable structural assignments (Definition 3.1). -/
structure AcyclicSCM (d : ℕ) (E N : Fin d → Type*) [∀ j, MeasurableSpace (E j)]
    [∀ j, MeasurableSpace (N j)] where
  /-- Parent-to-child directed graph. -/
  G : Digraph (Fin d)
  /-- Acyclicity of `G`. -/
  isAcyclic_G : G.IsAcyclic
  /-- Joint distribution $\tilde{\mathbb{P}}$ over exogenous noise variables. -/
  noiseMeasure : Measure (∀ j, N j)
  /-- `noiseMeasure` is a probability measure. -/
  isProbabilityMeasure_noise : IsProbabilityMeasure noiseMeasure := by infer_instance
  /-- Joint mutual independence of the noise coordinates. -/
  indep_noise : iIndepFun (fun j (n : ∀ i, N i) ↦ n j) noiseMeasure
  /-- Structural assignment $f_j(\mathbf{PA}_j, N_j)$ for variable $j$. -/
  f : ∀ j : Fin d, (∀ i : {i : Fin d // G.Adj i j}, E i.1) → N j → E j
  /-- Joint measurability of each structural assignment $f_j$. -/
  measurable_f :
    ∀ j : Fin d, Measurable (fun p : (∀ i : {i : Fin d // G.Adj i j}, E i.1) × N j ↦ f j p.1 p.2)

instance instIsProbabilityMeasureAcyclicSCMNoise {d : ℕ} {E N : Fin d → Type*}
    [∀ j, MeasurableSpace (E j)] [∀ j, MeasurableSpace (N j)] (M : AcyclicSCM d E N) :
    IsProbabilityMeasure M.noiseMeasure :=
  M.isProbabilityMeasure_noise

section PotentialOutcomesDefs

universe u

/-- Coordinate fiber family `(Z, Y, X)` on `Fin 3` carrying treatment (`0`), outcome (`1`), and
pre-treatment covariates (`2`). -/
abbrev POFiber (Z Y X : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => Z
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => X

/-- Coordinatewise measurable space structure on `POFiber Z Y X`. -/
instance instMeasurableSpacePOFiber (Z Y X : Type u) [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace X] : ∀ i : Fin 3, MeasurableSpace (POFiber Z Y X i)
  | ⟨0, _⟩ => ‹MeasurableSpace Z›
  | ⟨1, _⟩ => ‹MeasurableSpace Y›
  | ⟨2, _⟩ => ‹MeasurableSpace X›

/-- Assemble `(z, y, x)` into a point of `∀ i : Fin 3, POFiber Z Y X i`. -/
abbrev poTuple {Z Y X : Type u} (z : Z) (y : Y) (x : X) : ∀ i : Fin 3, POFiber Z Y X i
  | ⟨0, _⟩ => z
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => x

/-- A **potential outcomes model** on $(\tilde{\Omega}, \tilde{\mathscr{H}}, \tilde{\mathbb{P}})$
with treatment $Z$, jointly measurable potential outcomes $Y_z$, and covariate $X$ (Section 3.2). -/
structure PotentialOutcomesModel (Ω₀ Z Y X : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace X] where
  /-- Underlying probability measure $\tilde{\mathbb{P}}$ on $\tilde{\Omega}$. -/
  P₀ : Measure Ω₀
  /-- $\tilde{\mathbb{P}}$ is a probability measure. -/
  isProbabilityMeasure_P₀ : IsProbabilityMeasure P₀ := by infer_instance
  /-- Treatment random variable $Z : \tilde{\Omega} \to \mathcal{Z}$. -/
  treatment : Ω₀ → Z
  /-- Measurability of `treatment`. -/
  measurable_treatment : Measurable treatment
  /-- Family of potential outcome random variables $Y_z : \tilde{\Omega} \to \mathcal{Y}$. -/
  potentialOutcome : Z → Ω₀ → Y
  /-- Joint measurability of $(z, \omega_0) \mapsto Y_z(\omega_0)$. -/
  measurable_potentialOutcome : Measurable (Function.uncurry potentialOutcome)
  /-- Pre-treatment covariate random variable $X : \tilde{\Omega} \to \mathcal{X}$. -/
  covariate : Ω₀ → X
  /-- Measurability of `covariate`. -/
  measurable_covariate : Measurable covariate

instance instIsProbabilityMeasurePotentialOutcomesP₀ {Ω₀ Z Y X : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace X]
    (M : PotentialOutcomesModel Ω₀ Z Y X) : IsProbabilityMeasure M.P₀ :=
  M.isProbabilityMeasure_P₀

end PotentialOutcomesDefs

end Papers.arxiv_2305_17139
