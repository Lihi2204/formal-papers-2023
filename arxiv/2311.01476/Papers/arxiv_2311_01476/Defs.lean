module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, "Applications of the Theory
   of Aggregated Markov Processes in Stochastic Learning Theory", arXiv:2311.01476 (v1),
   https://arxiv.org/abs/2311.01476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.UnitInterval

/-!
# Shared Domain Definitions for `arXiv:2311.01476v1`

This module defines the discrete and continuous state/event carriers, aggregating projections, and
trial-to-trial deterministic state update operators for the two stochastic learning theory models
formalized from Fangyuan Lin, *Applications of the Theory of Aggregated Markov Processes in
Stochastic Learning Theory* (`arXiv:2311.01476v1`), Sections 2 and 2.1 (`main.tex:166-259`):

* Suppes (1959) discrete-location pattern learning model: `SuppesState`, `SuppesEvent`,
  `SuppesReducedEvent`, `SuppesFullState`, `SuppesReducedState`, `suppesEventProj`, `suppesProj`,
  `suppesUpdate`, and `suppesReducedUpdate`.
* Zeaman–House–Lovejoy (ZHL) T-maze discrimination model: `ArmConfig`, `Attention`, `ArmChoice`,
  `ZHLEvent`, `ZHLReducedEvent`, `zhlEventProj`, `ZHLReducedState`, `ZHLState`, `zhlStateProj`,
  `zhlJointProj`, `linearInc`, `linearDec`, `zhlUpdateV`, `zhlUpdateY`, `zhlUpdateZ`,
  `zhlReducedUpdate`, and `zhlUpdate`.
-/

public section

noncomputable section

open MeasureTheory
open scoped unitInterval

namespace Papers.arxiv_2311_01476

/-! ### Suppes Pattern Learning Model Carriers and Updates (`main.tex:166-188`) -/

section SuppesDefs

/-- The learning state space $X = (S \to Y)$ in the discrete-location Suppes pattern model, mapping
each stimulus pattern $s \in S$ to a predicted location $x_s \in Y$ on the rim of the disk. -/
abbrev SuppesState (S Y : Type*) : Type _ := S → Y

/-- The trial event space $E = S \times Y \times Y$ in the Suppes pattern model, where $(s, y, z)$
records the sampled stimulus pattern $s$, the prediction $y$, and the illuminated spot $z$. -/
abbrev SuppesEvent (S Y : Type*) : Type _ := S × Y × Y

/-- The reduced trial event space $S \times Y$ retaining $(s, z)$ and dropping prediction $y$. -/
abbrev SuppesReducedEvent (S Y : Type*) : Type _ := S × Y

/-- The full joint state-event space $(S \to Y) \times (S \times Y \times Y)$ for $(x, s, y, z)$. -/
abbrev SuppesFullState (S Y : Type*) : Type _ := (S → Y) × (S × Y × Y)

/-- The reduced joint state-event space $(S \to Y) \times (S \times Y)$ for $(x, s, z)$. -/
abbrev SuppesReducedState (S Y : Type*) : Type _ := (S → Y) × (S × Y)

variable {S Y : Type*}

/-- The event projection $(s, y, z) \mapsto (s, z)$ dropping the subject's prediction $y$. -/
def suppesEventProj (e : S × Y × Y) : S × Y := (e.1, e.2.2)

/-- Explicit formula for `suppesEventProj`. -/
theorem suppesEventProj_def (e : S × Y × Y) : suppesEventProj e = (e.1, e.2.2) := by rfl

/-- Evaluating `suppesEventProj` on $e = (s, y, z)$ extracts $(e_1, e_{2,2})$. -/
@[simp]
theorem suppesEventProj_apply (e : S × Y × Y) : suppesEventProj e = (e.1, e.2.2) := by rfl

/-- `suppesEventProj` coincides with $\mathrm{Prod.map}\ \mathrm{id}\ \mathrm{Prod.snd}$. -/
theorem suppesEventProj_eq_prodMap :
    (suppesEventProj : S × Y × Y → S × Y) = Prod.map id Prod.snd := by rfl

/-- Measurability of the event projection `suppesEventProj`. -/
theorem measurable_suppesEventProj [MeasurableSpace S] [MeasurableSpace Y] :
    Measurable (suppesEventProj : S × Y × Y → S × Y) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

/-- Surjectivity of `suppesEventProj` whenever the location space $Y$ is nonempty. -/
theorem surjective_suppesEventProj [Nonempty Y] :
    Function.Surjective (suppesEventProj : S × Y × Y → S × Y) :=
  fun ⟨s, z⟩ ↦ ⟨(s, Classical.arbitrary Y, z), rfl⟩

/-- The aggregating projection $(x, s, y, z) \mapsto (x, s, z)$ reducing the Suppes model from
$(S \to Y) \times (S \times Y \times Y)$ to $(S \to Y) \times (S \times Y)$ by omitting $y$. -/
def suppesProj (p : (S → Y) × (S × Y × Y)) : (S → Y) × (S × Y) := (p.1, p.2.1, p.2.2.2)

/-- Explicit formula for `suppesProj`. -/
theorem suppesProj_def (p : (S → Y) × (S × Y × Y)) : suppesProj p = (p.1, p.2.1, p.2.2.2) := by
  rfl

/-- Evaluating `suppesProj` on $p = (x, (s, y, z))$ extracts $(x, (s, z))$. -/
@[simp]
theorem suppesProj_apply (p : (S → Y) × (S × Y × Y)) :
    suppesProj p = (p.1, p.2.1, p.2.2.2) := by rfl

/-- `suppesProj` coincides with $\mathrm{Prod.map}\ \mathrm{id}\ \mathrm{suppesEventProj}$. -/
theorem suppesProj_eq_prodMap :
    (suppesProj : (S → Y) × (S × Y × Y) → (S → Y) × (S × Y)) = Prod.map id suppesEventProj := by
  rfl

/-- Two full state-event tuples have the same `suppesProj` projection if and only if they agree on
the learning state $x$, the sampled stimulus pattern $s$, and the illuminated spot $z$. -/
theorem suppesProj_eq_iff {p p' : (S → Y) × (S × Y × Y)} :
    suppesProj p = suppesProj p' ↔ p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2.2 = p'.2.2.2 := by
  simp [Prod.ext_iff]

/-- Measurability of the aggregating projection `suppesProj`. -/
theorem measurable_suppesProj [MeasurableSpace S] [MeasurableSpace Y] :
    Measurable (suppesProj : (S → Y) × (S × Y × Y) → (S → Y) × (S × Y)) :=
  measurable_id.prodMap measurable_suppesEventProj

/-- Surjectivity of `suppesProj` whenever the location space $Y$ is nonempty. -/
theorem surjective_suppesProj [Nonempty Y] :
    Function.Surjective (suppesProj : (S → Y) × (S × Y × Y) → (S → Y) × (S × Y)) :=
  fun ⟨x, s, z⟩ ↦ ⟨(x, s, Classical.arbitrary Y, z), rfl⟩

/-- The deterministic learning state transformation $u : (S \to Y) \times (S \times Y \times Y) \to
(S \to Y)$ in the Suppes pattern model: after observing illuminated spot $z$ on a trial with
sampled stimulus pattern $s$, $x_s$ is updated to $z$ while $x_t$ is unchanged for $t \neq s$. -/
def suppesUpdate [DecidableEq S] (x : S → Y) (e : S × Y × Y) : S → Y :=
  Function.update x e.1 e.2.2

/-- Explicit formula for `suppesUpdate`. -/
theorem suppesUpdate_def [DecidableEq S] (x : S → Y) (e : S × Y × Y) :
    suppesUpdate x e = Function.update x e.1 e.2.2 := by rfl

/-- On the sampled stimulus pattern $s$, `suppesUpdate x (s, y, z)` updates $x_s$ to $z$. -/
@[simp]
theorem suppesUpdate_same [DecidableEq S] (x : S → Y) (s : S) (y z : Y) :
    suppesUpdate x (s, y, z) s = z := by rw [suppesUpdate_def, Function.update_self]

/-- On any stimulus pattern $t \neq s$, `suppesUpdate x (s, y, z)` leaves $x_t$ unchanged. -/
@[simp]
theorem suppesUpdate_of_ne [DecidableEq S] (x : S → Y) (s t : S) (y z : Y) (h : t ≠ s) :
    suppesUpdate x (s, y, z) t = x t := by rw [suppesUpdate_def, Function.update_of_ne h]

/-- Pointwise evaluation formula for `suppesUpdate x e t`. -/
theorem suppesUpdate_apply [DecidableEq S] (x : S → Y) (e : S × Y × Y) (t : S) :
    suppesUpdate x e t = if t = e.1 then e.2.2 else x t := by
  rw [suppesUpdate, Function.update_apply]

/-- Key structural observation (`main.tex:183`): the learning state update $u(x, (s, y, z))$ is
independent of the prediction $y$ made by the subject. -/
theorem suppesUpdate_independent_of_prediction [DecidableEq S] (x : S → Y) (s : S)
    (y₁ y₂ z : Y) : suppesUpdate x (s, y₁, z) = suppesUpdate x (s, y₂, z) := by rfl

/-- The reduced learning state transformation on $(S \to Y) \times (S \times Y)$, updating
$x_s \mapsto z$ from the reduced event $r = (s, z)$ alone. -/
def suppesReducedUpdate [DecidableEq S] (x : S → Y) (r : S × Y) : S → Y :=
  Function.update x r.1 r.2

/-- Explicit formula for `suppesReducedUpdate`. -/
theorem suppesReducedUpdate_def [DecidableEq S] (x : S → Y) (r : S × Y) :
    suppesReducedUpdate x r = Function.update x r.1 r.2 := by rfl

/-- On the sampled stimulus pattern $s$, `suppesReducedUpdate x (s, z)` updates $x_s$ to $z$. -/
@[simp]
theorem suppesReducedUpdate_same [DecidableEq S] (x : S → Y) (s : S) (z : Y) :
    suppesReducedUpdate x (s, z) s = z := by rw [suppesReducedUpdate_def, Function.update_self]

/-- On any stimulus pattern $t \neq s$, `suppesReducedUpdate x (s, z)` leaves $x_t$ unchanged. -/
@[simp]
theorem suppesReducedUpdate_of_ne [DecidableEq S] (x : S → Y) (s t : S) (z : Y) (h : t ≠ s) :
    suppesReducedUpdate x (s, z) t = x t := by rw [suppesReducedUpdate_def, Function.update_of_ne h]

/-- Pointwise evaluation formula for `suppesReducedUpdate x r t`. -/
theorem suppesReducedUpdate_apply [DecidableEq S] (x : S → Y) (r : S × Y) (t : S) :
    suppesReducedUpdate x r t = if t = r.1 then r.2 else x t := by
  rw [suppesReducedUpdate, Function.update_apply]

/-- The full learning state update `suppesUpdate x e` factors through `suppesReducedUpdate` and the
reduced trial event `(e.1, e.2.2)`. -/
theorem suppesUpdate_eq_suppesReducedUpdate [DecidableEq S] (x : S → Y) (e : S × Y × Y) :
    suppesUpdate x e = suppesReducedUpdate x (e.1, e.2.2) := by rfl

/-- If two full state-event tuples $p, p' \in (S \to Y) \times (S \times Y \times Y)$ have the same
reduced projection `suppesProj p = suppesProj p'`, they produce the same next learning state. -/
theorem suppesUpdate_eq_of_suppesProj_eq [DecidableEq S]
    {p p' : (S → Y) × (S × Y × Y)} (h : suppesProj p = suppesProj p') :
    suppesUpdate p.1 p.2 = suppesUpdate p'.1 p'.2 := by
  rcases suppesProj_eq_iff.1 h with ⟨hx, hs, hz⟩
  rw [suppesUpdate_def, suppesUpdate_def, hx, hs, hz]

/-- Joint measurability of the uncurried reduced state transformation
$\mathrm{uncurry}(\mathrm{suppesReducedUpdate}) : (S \to Y) \times (S \times Y) \to (S \to Y)$. -/
theorem measurable_uncurry_suppesReducedUpdate [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] :
    Measurable (Function.uncurry (suppesReducedUpdate : (S → Y) → S × Y → S → Y)) := by
  refine Measurable.of_eval fun t ↦ ?_
  change Measurable fun p : (S → Y) × (S × Y) ↦ suppesReducedUpdate p.1 p.2 t
  simp_rw [suppesReducedUpdate_apply, @eq_comm _ t]
  refine Measurable.ite ?_ (measurable_snd.comp measurable_snd)
    ((measurable_pi_apply t).comp measurable_fst)
  exact (measurableSet_singleton t).preimage (measurable_fst.comp measurable_snd)

/-- Joint measurability of the uncurried full state transformation
$\mathrm{uncurry}(\mathrm{suppesUpdate}) : (S \to Y) \times (S \times Y \times Y) \to (S \to Y)$. -/
theorem measurable_uncurry_suppesUpdate [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Y] :
    Measurable (Function.uncurry (suppesUpdate : (S → Y) → S × Y × Y → S → Y)) :=
  measurable_uncurry_suppesReducedUpdate.comp measurable_suppesProj

end SuppesDefs

/-! ### ZHL T-Maze Model Carriers, Projections, and Linear Operators (`main.tex:200-239`) -/

section ZHLDefs

/-- Left/right brightness configurations of the T-maze arms on a trial: `whiteLeftBlackRight`
represents $(W, B)$ (white arm on left, black rewarded arm on right) and `blackLeftWhiteRight`
represents $(B, W)$ (black rewarded arm on left, white arm on right). -/
inductive ArmConfig : Type
  | whiteLeftBlackRight
  | blackLeftWhiteRight
  deriving DecidableEq

instance : Inhabited ArmConfig := ⟨.whiteLeftBlackRight⟩
instance : MeasurableSpace ArmConfig := ⊤
instance : DiscreteMeasurableSpace ArmConfig := ⟨fun _ ↦ trivial⟩
instance : Fintype ArmConfig where
  elems := {.whiteLeftBlackRight, .blackLeftWhiteRight}
  complete := by rintro (_ | _) <;> decide

/-- Sum of a function over `ArmConfig` expanded into $(W, B)$ and $(B, W)$. -/
theorem sum_armConfig {M : Type*} [AddCommMonoid M] (f : ArmConfig → M) :
    ∑ s : ArmConfig, f s = f .whiteLeftBlackRight + f .blackLeftWhiteRight :=
  Finset.sum_pair (by decide)

/-- Attention state of the rat on a trial: `br` represents attending to arm brightness and `pos`
represents attending to arm position. -/
inductive Attention : Type
  | br
  | pos
  deriving DecidableEq

instance : Inhabited Attention := ⟨.br⟩
instance : MeasurableSpace Attention := ⊤
instance : DiscreteMeasurableSpace Attention := ⟨fun _ ↦ trivial⟩
instance : Fintype Attention where
  elems := {.br, .pos}
  complete := by rintro (_ | _) <;> decide

/-- Sum of a function over `Attention` expanded into $\mathrm{br}$ and $\mathrm{pos}$. -/
theorem sum_attention {M : Type*} [AddCommMonoid M] (f : Attention → M) :
    ∑ a : Attention, f a = f .br + f .pos :=
  Finset.sum_pair (by decide)

/-- Brightness identity of the T-maze arm chosen by the rat on a trial: `black` represents choosing
the dark rewarded arm $B$ and `white` represents choosing the bright unrewarded arm $W$. -/
inductive ArmChoice : Type
  | black
  | white
  deriving DecidableEq

instance : Inhabited ArmChoice := ⟨.black⟩
instance : MeasurableSpace ArmChoice := ⊤
instance : DiscreteMeasurableSpace ArmChoice := ⟨fun _ ↦ trivial⟩
instance : Fintype ArmChoice where
  elems := {.black, .white}
  complete := by rintro (_ | _) <;> decide

/-- Sum of a function over `ArmChoice` expanded into $B$ and $W$. -/
theorem sum_armChoice {M : Type*} [AddCommMonoid M] (f : ArmChoice → M) :
    ∑ r : ArmChoice, f r = f .black + f .white :=
  Finset.sum_pair (by decide)

/-- Full trial outcome event $E_n = (S_n, A_n, R_n)$ in the ZHL T-maze model, recording arm
configuration $S_n$, attention state $A_n$, and chosen arm brightness $R_n$. -/
abbrev ZHLEvent : Type := ArmConfig × Attention × ArmChoice

/-- Reduced trial outcome event $(A_n, R_n)$ in the ZHL T-maze model after forgetting the physical
left/right location $S_n$ of the black arm. -/
abbrev ZHLReducedEvent : Type := Attention × ArmChoice

/-- The event projection $\Psi : \mathrm{ZHLEvent} \to \mathrm{ZHLReducedEvent}$ defined by
$\Psi(s, a, r) = (a, r)$, dropping the arm configuration coordinate $s$. -/
def zhlEventProj (e : ZHLEvent) : ZHLReducedEvent := (e.2.1, e.2.2)

/-- Explicit formula for `zhlEventProj`. -/
theorem zhlEventProj_def (e : ZHLEvent) : zhlEventProj e = (e.2.1, e.2.2) := by rfl

/-- Evaluating `zhlEventProj` on $e = (s, a, r)$ drops $s$ and returns $e_2 = (a, r)$. -/
@[simp]
theorem zhlEventProj_apply (e : ZHLEvent) : zhlEventProj e = e.2 := by rfl

/-- The event projection `zhlEventProj` coincides with `Prod.snd`. -/
theorem zhlEventProj_eq_snd : zhlEventProj = Prod.snd := by rfl

/-- The event projection $\Psi(s, a, r) = (a, r)$ is measurable. -/
theorem measurable_zhlEventProj : Measurable zhlEventProj := measurable_snd

/-- Surjectivity of the event projection $\Psi(s, a, r) = (a, r)$. -/
theorem surjective_zhlEventProj : Function.Surjective zhlEventProj :=
  fun ar ↦ ⟨(.whiteLeftBlackRight, ar), rfl⟩

/-- The reduced 2-dimensional continuous state space $[0, 1] \times [0, 1]$ for $(V_n, Y_n)$, where
$V_n = \Pr(\mathrm{br})$ and $Y_n = \Pr(B \mid \mathrm{br})$. -/
abbrev ZHLReducedState : Type := unitInterval × unitInterval

/-- The full 3-dimensional continuous state space $([0, 1] \times [0, 1]) \times [0, 1]$ for
$X_n = ((V_n, Y_n), Z_n)$, where $Z_n = \Pr(L \mid \mathrm{pos})$. -/
abbrev ZHLState : Type := ZHLReducedState × unitInterval

/-- The state coordinate projection $\Phi : \mathrm{ZHLState} \to \mathrm{ZHLReducedState}$ defined
by $\Phi((v, y), z) = (v, y)$, discarding the position-bias coordinate $z$. -/
def zhlStateProj (x : ZHLState) : ZHLReducedState := x.1

/-- Explicit formula for `zhlStateProj`. -/
theorem zhlStateProj_def (x : ZHLState) : zhlStateProj x = x.1 := by rfl

/-- Evaluating `zhlStateProj` on $x = ((v, y), z)$ returns $x_1 = (v, y)$. -/
@[simp]
theorem zhlStateProj_apply (x : ZHLState) : zhlStateProj x = x.1 := by rfl

/-- The coordinate projection `zhlStateProj` coincides definitionally with `Prod.fst`. -/
theorem zhlStateProj_eq_fst : zhlStateProj = Prod.fst := by rfl

/-- The state coordinate projection $\Phi((v, y), z) = (v, y)$ is measurable. -/
theorem measurable_zhlStateProj : Measurable zhlStateProj := measurable_fst

/-- Surjectivity of the state coordinate projection $\Phi((v, y), z) = (v, y)$. -/
theorem surjective_zhlStateProj : Function.Surjective zhlStateProj :=
  fun vy ↦ ⟨(vy, 0), rfl⟩

/-- The joint state-event projection $\Phi \times \Psi$ mapping $((v, y, z), (s, a, r))$ to
$((v, y), (a, r))$. -/
def zhlJointProj (q : ZHLState × ZHLEvent) : ZHLReducedState × ZHLReducedEvent :=
  Prod.map zhlStateProj zhlEventProj q

/-- Explicit formula for `zhlJointProj`. -/
theorem zhlJointProj_def (q : ZHLState × ZHLEvent) :
    zhlJointProj q = (zhlStateProj q.1, zhlEventProj q.2) := by rfl

/-- Evaluating `zhlJointProj` on $(x, e)$ projects both state and event coordinates. -/
@[simp]
theorem zhlJointProj_apply (x : ZHLState) (e : ZHLEvent) :
    zhlJointProj (x, e) = (zhlStateProj x, zhlEventProj e) := by rfl

/-- The joint state-event projection `zhlJointProj` is measurable. -/
theorem measurable_zhlJointProj : Measurable zhlJointProj :=
  measurable_zhlStateProj.prodMap measurable_zhlEventProj

/-- Embedding of an open-unit-interval learning rate $\phi \in (0, 1)$ into $[0, 1]$. -/
def openUnitToUnit (φ : Set.Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨φ.1, le_of_lt φ.2.1, le_of_lt φ.2.2⟩

/-- Real coercion of `openUnitToUnit φ` equals `(φ : ℝ)`. -/
@[simp]
theorem coe_openUnitToUnit (φ : Set.Ioo (0 : ℝ) 1) : (openUnitToUnit φ : ℝ) = (φ : ℝ) := by rfl

/-- Positivity of an open-unit-interval parameter $\phi \in (0, 1)$. -/
theorem coe_openUnit_pos (φ : Set.Ioo (0 : ℝ) 1) : 0 < (φ : ℝ) := φ.2.1

/-- Strict upper bound $(φ : ℝ) < 1$ for $\phi \in (0, 1)$. -/
theorem coe_openUnit_lt_one (φ : Set.Ioo (0 : ℝ) 1) : (φ : ℝ) < 1 := φ.2.2

/-- Linear learning increase operator $x \mapsto x + \phi (1 - x)$ on $[0, 1]$ with rate
$\phi \in [0, 1]$. -/
def linearInc (φ x : unitInterval) : unitInterval :=
  ⟨(x : ℝ) + (φ : ℝ) * (1 - (x : ℝ)), by
    constructor
    · exact add_nonneg (unitInterval.nonneg x)
        (mul_nonneg (unitInterval.nonneg φ) (unitInterval.one_sub_nonneg x))
    · have hle : (x : ℝ) + (φ : ℝ) * (1 - (x : ℝ)) =
          1 - (1 - (φ : ℝ)) * (1 - (x : ℝ)) := by ring
      rw [hle, sub_le_self_iff]
      exact mul_nonneg (unitInterval.one_sub_nonneg φ) (unitInterval.one_sub_nonneg x)⟩

/-- Real coercion of `linearInc φ x`. -/
@[simp]
theorem coe_linearInc (φ x : unitInterval) :
    (linearInc φ x : ℝ) = (x : ℝ) + (φ : ℝ) * (1 - (x : ℝ)) := by rfl

/-- For fixed learning rate $\phi \in [0, 1]$, `linearInc φ` is continuous. -/
theorem continuous_linearInc (φ : unitInterval) : Continuous (linearInc φ) := by
  unfold linearInc; fun_prop

/-- For fixed learning rate $\phi \in [0, 1]$, `linearInc φ` is measurable. -/
theorem measurable_linearInc (φ : unitInterval) : Measurable (linearInc φ) :=
  (continuous_linearInc φ).measurable

/-- When $\phi > 0$ and $x < 1$, `linearInc φ x` strictly increases $x$. -/
theorem lt_linearInc {φ x : unitInterval} (hφ : 0 < (φ : ℝ)) (hx : (x : ℝ) < 1) :
    x < linearInc φ x := by
  change (x : ℝ) < (linearInc φ x : ℝ)
  rw [coe_linearInc, lt_add_iff_pos_right]
  exact mul_pos hφ (sub_pos.mpr hx)

/-- Linear learning decrease operator $x \mapsto x - \phi x = (1 - \phi) x$ on $[0, 1]$ with rate
$\phi \in [0, 1]$. -/
def linearDec (φ x : unitInterval) : unitInterval :=
  ⟨(x : ℝ) - (φ : ℝ) * (x : ℝ), by
    have hfac : (x : ℝ) - (φ : ℝ) * (x : ℝ) = (1 - (φ : ℝ)) * (x : ℝ) := by ring
    constructor
    · rw [hfac]
      exact mul_nonneg (unitInterval.one_sub_nonneg φ) (unitInterval.nonneg x)
    · exact (sub_le_self _ (mul_nonneg (unitInterval.nonneg φ) (unitInterval.nonneg x))).trans
        (unitInterval.le_one x)⟩

/-- Real coercion of `linearDec φ x`. -/
@[simp]
theorem coe_linearDec (φ x : unitInterval) :
    (linearDec φ x : ℝ) = (x : ℝ) - (φ : ℝ) * (x : ℝ) := by rfl

/-- For fixed learning rate $\phi \in [0, 1]$, `linearDec φ` is continuous. -/
theorem continuous_linearDec (φ : unitInterval) : Continuous (linearDec φ) := by
  unfold linearDec; fun_prop

/-- For fixed learning rate $\phi \in [0, 1]$, `linearDec φ` is measurable. -/
theorem measurable_linearDec (φ : unitInterval) : Measurable (linearDec φ) :=
  (continuous_linearDec φ).measurable

/-- When $\phi > 0$ and $x > 0$, `linearDec φ x` strictly decreases $x$. -/
theorem linearDec_lt {φ x : unitInterval} (hφ : 0 < (φ : ℝ)) (hx : 0 < (x : ℝ)) :
    linearDec φ x < x := by
  change (linearDec φ x : ℝ) < (x : ℝ)
  rw [coe_linearDec, sub_lt_self_iff]
  exact mul_pos hφ hx

/-- Trial-to-trial update of $V_n = \Pr(\mathrm{br})$ with open-unit learning rates
$\phi_1, \phi_2, \phi_3, \phi_4 \in (0, 1)$: increases linearly on $(\mathrm{br}, B)$ and
$(\mathrm{pos}, W)$, and decreases linearly on $(\mathrm{br}, W)$ and $(\mathrm{pos}, B)$. -/
def zhlUpdateV (φ₁ φ₂ φ₃ φ₄ : Set.Ioo (0 : ℝ) 1) (v : unitInterval) (a : Attention)
    (r : ArmChoice) : unitInterval :=
  match a, r with
  | .br, .black => linearInc (openUnitToUnit φ₁) v
  | .br, .white => linearDec (openUnitToUnit φ₂) v
  | .pos, .white => linearInc (openUnitToUnit φ₃) v
  | .pos, .black => linearDec (openUnitToUnit φ₄) v

/-- Trial-to-trial update of $Y_n = \Pr(B \mid \mathrm{br})$ with learning rates
$\theta_1, \theta_2 \in (0, 1)$: increases linearly when $a = \mathrm{br}$ and stays constant when
$a = \mathrm{pos}$. -/
def zhlUpdateY (θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) (y : unitInterval) (a : Attention) (r : ArmChoice) :
    unitInterval :=
  match a, r with
  | .br, .black => linearInc (openUnitToUnit θ₁) y
  | .br, .white => linearInc (openUnitToUnit θ₂) y
  | .pos, _ => y

/-- Trial-to-trial update of $Z_n = \Pr(L \mid \mathrm{pos})$ with learning rates
$\psi_1, \psi_2 \in (0, 1)$: stays constant when $a = \mathrm{br}$, increases linearly when
$a = \mathrm{pos}$ and $s = (B, W)$, and decreases linearly when $a = \mathrm{pos}$ and
$s = (W, B)$. -/
def zhlUpdateZ (ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (z : unitInterval) (s : ArmConfig) (a : Attention) :
    unitInterval :=
  match a, s with
  | .br, _ => z
  | .pos, .blackLeftWhiteRight => linearInc (openUnitToUnit ψ₁) z
  | .pos, .whiteLeftBlackRight => linearDec (openUnitToUnit ψ₂) z

/-- Reduced trial-to-trial state update $\bar{u}((V_n, Y_n), (A_n, R_n)) = (V_{n+1}, Y_{n+1})$. -/
def zhlReducedUpdate (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) (vy : ZHLReducedState)
    (ar : ZHLReducedEvent) : ZHLReducedState :=
  (zhlUpdateV φ₁ φ₂ φ₃ φ₄ vy.1 ar.1 ar.2, zhlUpdateY θ₁ θ₂ vy.2 ar.1 ar.2)

/-- Explicit formula for `zhlReducedUpdate`. -/
theorem zhlReducedUpdate_def (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) (vy : ZHLReducedState)
    (ar : ZHLReducedEvent) :
    zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ vy ar =
      (zhlUpdateV φ₁ φ₂ φ₃ φ₄ vy.1 ar.1 ar.2, zhlUpdateY θ₁ θ₂ vy.2 ar.1 ar.2) := by rfl

/-- Full 3-dimensional trial-to-trial state update $X_{n+1} = u(X_n, E_n)$. -/
def zhlUpdate (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState) (e : ZHLEvent) :
    ZHLState :=
  (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ x.1 (zhlEventProj e),
    zhlUpdateZ ψ₁ ψ₂ x.2 e.1 e.2.1)

/-- Explicit formula for `zhlUpdate`. -/
theorem zhlUpdate_def (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (e : ZHLEvent) :
    zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x e =
      (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ x.1 (zhlEventProj e),
        zhlUpdateZ ψ₁ ψ₂ x.2 e.1 e.2.1) := by rfl

/-- On event $e = ((B, W), \mathrm{br}, B)$, $V_{n+1}$ is updated to $V_n + \phi_1 (1 - V_n)$. -/
@[simp]
theorem coe_zhlUpdate_V_blackLeft_br_black (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1)
    (x : ZHLState) :
    ((zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (.blackLeftWhiteRight, .br, .black)).1.1 : ℝ) =
      (x.1.1 : ℝ) + (φ₁ : ℝ) * (1 - (x.1.1 : ℝ)) := by rfl

/-- On event $e = ((B, W), \mathrm{br}, W)$, $V_{n+1}$ is updated to $V_n - \phi_2 V_n$. -/
@[simp]
theorem coe_zhlUpdate_V_blackLeft_br_white (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1)
    (x : ZHLState) :
    ((zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (.blackLeftWhiteRight, .br, .white)).1.1 : ℝ) =
      (x.1.1 : ℝ) - (φ₂ : ℝ) * (x.1.1 : ℝ) := by rfl

/-- When the rat attends to brightness ($A_n = \mathrm{br}$), $Z_n$ does not change. -/
@[simp]
theorem zhlUpdate_Z_br (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (s : ArmConfig) (r : ArmChoice) :
    (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (s, .br, r)).2 = x.2 := by rfl

/-- When the rat attends to position ($A_n = \mathrm{pos}$), $Y_n$ does not change. -/
@[simp]
theorem zhlUpdate_Y_pos (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (s : ArmConfig) (r : ArmChoice) :
    (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (s, .pos, r)).1.2 = x.1.2 := by rfl

/-- When $A_n = \mathrm{pos}$ and $S_n = (B, W)$, $Z_n$ increases linearly with rate $\psi_1$. -/
@[simp]
theorem zhlUpdate_Z_pos_blackLeft (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (r : ArmChoice) :
    (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (.blackLeftWhiteRight, .pos, r)).2 =
      linearInc (openUnitToUnit ψ₁) x.2 := by rfl

/-- When $A_n = \mathrm{pos}$ and $S_n = (W, B)$, $Z_n$ decreases linearly with rate $\psi_2$. -/
@[simp]
theorem zhlUpdate_Z_pos_whiteLeft (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (r : ArmChoice) :
    (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x (.whiteLeftBlackRight, .pos, r)).2 =
      linearDec (openUnitToUnit ψ₂) x.2 := by rfl

/-- **Key update factorization.** The $(V, Y)$-projection of $X_{n+1} = u(X_n, E_n)$ depends only on
$\Phi(X_n) = (V_n, Y_n)$ and $\Psi(E_n) = (A_n, R_n)$:
$\Phi(u(x, e)) = \bar{u}(\Phi(x), \Psi(e))$. -/
theorem zhlStateProj_zhlUpdate (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (x : ZHLState)
    (e : ZHLEvent) :
    zhlStateProj (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ x e) =
      zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ (zhlStateProj x) (zhlEventProj e) := by rfl

private theorem measurable_uncurry_of_countable_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ b : β, Measurable (fun a ↦ f a b)) :
    Measurable (Function.uncurry f) := by
  intro s hs
  have hpre : Function.uncurry f ⁻¹' s = ⋃ b : β, ((fun a ↦ f a b) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun b ↦ (hf b hs).prod (measurableSet_singleton b)

/-- For each fixed $a$ and $r$, `v ↦ zhlUpdateV φ₁ φ₂ φ₃ φ₄ v a r` is measurable. -/
theorem measurable_zhlUpdateV (φ₁ φ₂ φ₃ φ₄ : Set.Ioo (0 : ℝ) 1) (a : Attention) (r : ArmChoice) :
    Measurable (fun v : unitInterval ↦ zhlUpdateV φ₁ φ₂ φ₃ φ₄ v a r) := by
  cases a <;> cases r
  · exact measurable_linearInc (openUnitToUnit φ₁)
  · exact measurable_linearDec (openUnitToUnit φ₂)
  · exact measurable_linearDec (openUnitToUnit φ₄)
  · exact measurable_linearInc (openUnitToUnit φ₃)

/-- For each fixed $a$ and $r$, `y ↦ zhlUpdateY θ₁ θ₂ y a r` is measurable. -/
theorem measurable_zhlUpdateY (θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) (a : Attention) (r : ArmChoice) :
    Measurable (fun y : unitInterval ↦ zhlUpdateY θ₁ θ₂ y a r) := by
  cases a <;> cases r
  · exact measurable_linearInc (openUnitToUnit θ₁)
  · exact measurable_linearInc (openUnitToUnit θ₂)
  · exact measurable_id
  · exact measurable_id

/-- For each fixed $s$ and $a$, `z ↦ zhlUpdateZ ψ₁ ψ₂ z s a` is measurable. -/
theorem measurable_zhlUpdateZ (ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) (s : ArmConfig) (a : Attention) :
    Measurable (fun z : unitInterval ↦ zhlUpdateZ ψ₁ ψ₂ z s a) := by
  cases a <;> cases s
  · exact measurable_id
  · exact measurable_id
  · exact measurable_linearDec (openUnitToUnit ψ₂)
  · exact measurable_linearInc (openUnitToUnit ψ₁)

/-- The reduced trial-to-trial state transformation `zhlReducedUpdate` is jointly measurable. -/
theorem measurable_zhlReducedUpdate (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ : Set.Ioo (0 : ℝ) 1) :
    Measurable (Function.uncurry (zhlReducedUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂)) :=
  measurable_uncurry_of_countable_right fun ar ↦
    ((measurable_zhlUpdateV φ₁ φ₂ φ₃ φ₄ ar.1 ar.2).comp measurable_fst).prodMk
      ((measurable_zhlUpdateY θ₁ θ₂ ar.1 ar.2).comp measurable_snd)

/-- The full 3D trial-to-trial state transformation `zhlUpdate` is jointly measurable. -/
theorem measurable_zhlUpdate (φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂ : Set.Ioo (0 : ℝ) 1) :
    Measurable (Function.uncurry (zhlUpdate φ₁ φ₂ φ₃ φ₄ θ₁ θ₂ ψ₁ ψ₂)) :=
  measurable_uncurry_of_countable_right fun e ↦
    (((measurable_zhlUpdateV φ₁ φ₂ φ₃ φ₄ e.2.1 e.2.2).comp
        (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_zhlUpdateY θ₁ θ₂ e.2.1 e.2.2).comp
        (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_zhlUpdateZ ψ₁ ψ₂ e.1 e.2.1).comp measurable_snd)

end ZHLDefs

end Papers.arxiv_2311_01476

end
