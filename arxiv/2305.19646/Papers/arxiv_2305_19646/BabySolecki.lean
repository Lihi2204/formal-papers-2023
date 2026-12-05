module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers

/-!
# Baby Solecki Dichotomy and Section 4.3 Definitions

Formalization of Section 4.3's definitions (`main.tex:1154–1170`) and the Baby Solecki Dichotomy
(Theorem 4.10, `thm:baby_solecki`, `main.tex:1183–1255`) from Lutz and Siskind,
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024):

- $\sigma$-continuous functions (`IsSigmaContinuous`) and continuous reducibility
  ($f \le_c g$, `ContinuousReducible`).
- The unfolded perfect-set game for a function $f : 2^\omega \to 2^\omega$ (`decodeMoveOne`,
  `encodeMoveOne`, `Incompat`, `chosenPair`, `babySoleckiPair`, `LegalMoveOne`, `babySoleckiX`,
  `babySoleckiY`, `babySoleckiPayoff`), together with continuity of the limit maps, closedness of
  the legal-moves set, and Borel/projective complexity of the payoff set.
- Theorem 4.10 (`thm:baby_solecki`): if `babySoleckiPayoff f` is determined, then either
  $\mathrm{range}(f)$ is countable or $\mathrm{id} \le_c f$ (`baby_solecki_of_isDetermined`), with
  unconditional Borel specialization via Martin's Borel determinacy (`baby_solecki_borel`) and
  projective specialization under Projective Determinacy (`baby_solecki_projective`).

## Main declarations
* `Papers.arxiv_2305_19646.IsSigmaContinuous`,
  `Papers.arxiv_2305_19646.ContinuousReducible`.
* `Papers.arxiv_2305_19646.decodeMoveOne`, `Papers.arxiv_2305_19646.encodeMoveOne`,
  `Papers.arxiv_2305_19646.Incompat`, `Papers.arxiv_2305_19646.chosenPair`,
  `Papers.arxiv_2305_19646.babySoleckiPair`, `Papers.arxiv_2305_19646.LegalMoveOne`,
  `Papers.arxiv_2305_19646.babySoleckiX`, `Papers.arxiv_2305_19646.babySoleckiY`,
  `Papers.arxiv_2305_19646.babySoleckiPayoff`.
* `Papers.arxiv_2305_19646.isClosed_legalMoves`,
  `Papers.arxiv_2305_19646.measurableSet_babySoleckiPayoff`,
  `Papers.arxiv_2305_19646.isProjectiveSet_babySoleckiPayoff`.
* `Papers.arxiv_2305_19646.baby_solecki_of_isDetermined`,
  `Papers.arxiv_2305_19646.baby_solecki_borel`,
  `Papers.arxiv_2305_19646.baby_solecki_projective`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 4.3, Definition (`main.tex:1154–1156`): `IsSigmaContinuous`.
  - Section 4.3, Definition (`main.tex:1160–1170`): `ContinuousReducible`.
  - Section 4.3, Theorem 4.10 (`thm:baby_solecki`, `main.tex:1183–1255`):
    `babySoleckiPayoff`, `baby_solecki_of_isDetermined`, `baby_solecki_borel`,
    `baby_solecki_projective`.

## Formalization Notes
None in this module (the minor typo `$n > 1$` in the formal game rule at `main.tex:1225`, which
the informal description at `main.tex:1204–1212` already states for every turn after turn `0`, is
handled silently as $n \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive MeasureTheory PiNat Set TopologicalSpace Topology

/-! ### $\sigma$-continuity and continuous reducibility (`main.tex:1154–1170`) -/

/-- A function `f : 2^ω → 2^ω` is **$\sigma$-continuous** (`main.tex:1154`) if Cantor space admits
a countable partition into pieces on each of which `f` is continuous in the subspace topology. -/
def IsSigmaContinuous (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ A : ℕ → Set (ℕ → Bool), (⋃ n, A n) = Set.univ ∧
    (Pairwise fun m n ↦ Disjoint (A m) (A n)) ∧ ∀ n, ContinuousOn f (A n)

/-- Definitional unfolding of `IsSigmaContinuous`. -/
theorem isSigmaContinuous_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsSigmaContinuous f =
      ∃ A : ℕ → Set (ℕ → Bool), (⋃ n, A n) = Set.univ ∧
        (Pairwise fun m n ↦ Disjoint (A m) (A n)) ∧ ∀ n, ContinuousOn f (A n) := rfl

/-- `f` is **continuously reducible** to `g` ($f \le_c g$, `main.tex:1160–1170`) if there exist
continuous $\phi : 2^\omega \to 2^\omega$ and partial continuous $\psi$ defined on
$\mathrm{range}(g \circ \phi)$ such that $\psi(g(\phi(x))) = f(x)$ for all $x \in 2^\omega$. -/
def ContinuousReducible (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ (φ ψ : (ℕ → Bool) → (ℕ → Bool)), Continuous φ ∧ ContinuousOn ψ (Set.range (g ∘ φ)) ∧
    ∀ x : ℕ → Bool, ψ (g (φ x)) = f x

/-- Definitional unfolding of `ContinuousReducible`. -/
theorem continuousReducible_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    ContinuousReducible f g =
      ∃ (φ ψ : (ℕ → Bool) → (ℕ → Bool)), Continuous φ ∧ ContinuousOn ψ (Set.range (g ∘ φ)) ∧
        ∀ x : ℕ → Bool, ψ (g (φ x)) = f x := rfl

/-- Observation at the start of the proof of Theorem 4.10 (`main.tex:1191–1198`): if
`φ : 2^ω → 2^ω` is continuous and `f ∘ φ` is continuous and injective, then `id ≤_c f`. -/
theorem continuousReducible_id_of_continuous_injective_comp
    {f φ : (ℕ → Bool) → (ℕ → Bool)} (hφ : Continuous φ)
    (hcomp : Continuous (f ∘ φ)) (hinj : Function.Injective (f ∘ φ)) :
    ContinuousReducible id f := by
  classical
  let e : (ℕ → Bool) ≃ₜ Set.range (f ∘ φ) :=
    (hcomp.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let ψ : (ℕ → Bool) → (ℕ → Bool) :=
    fun y ↦ if hy : y ∈ Set.range (f ∘ φ) then e.symm ⟨y, hy⟩ else zeroReal
  refine ⟨φ, ψ, hφ, ?_, fun x ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.range (f ∘ φ)).domRestrict ψ = e.symm := by
      funext ⟨y, hy⟩
      exact dite_eq_left hy
    rw [hEq]
    exact e.symm.continuous
  · have hx : f (φ x) ∈ Set.range (f ∘ φ) := ⟨x, rfl⟩
    simp only [ψ, dite_eq_left hx, id_eq]
    exact e.symm_apply_apply x

/-! ### Unfolded perfect-set game (`main.tex:1201–1232`) -/

/-- Decode a natural-number move `m` by Player I into two pairs of finite binary strings
`((σ₀, τ₀), (σ₁, τ₁))`. -/
def decodeMoveOne (m : ℕ) : (List Bool × List Bool) × (List Bool × List Bool) :=
  ((List.ofNatBool m.unpair.1.unpair.1, List.ofNatBool m.unpair.1.unpair.2),
   (List.ofNatBool m.unpair.2.unpair.1, List.ofNatBool m.unpair.2.unpair.2))

/-- Definitional unfolding of `decodeMoveOne`. -/
theorem decodeMoveOne_def (m : ℕ) :
    decodeMoveOne m =
      ((List.ofNatBool m.unpair.1.unpair.1, List.ofNatBool m.unpair.1.unpair.2),
       (List.ofNatBool m.unpair.2.unpair.1, List.ofNatBool m.unpair.2.unpair.2)) := rfl

/-- Encode two pairs of finite binary strings `((σ₀, τ₀), (σ₁, τ₁))` as a natural-number move for
Player I. -/
def encodeMoveOne (mv : (List Bool × List Bool) × (List Bool × List Bool)) : ℕ :=
  Nat.pair (Nat.pair (Encodable.encode mv.1.1) (Encodable.encode mv.1.2))
    (Nat.pair (Encodable.encode mv.2.1) (Encodable.encode mv.2.2))

/-- Definitional unfolding of `encodeMoveOne`. -/
theorem encodeMoveOne_def (mv : (List Bool × List Bool) × (List Bool × List Bool)) :
    encodeMoveOne mv =
      Nat.pair (Nat.pair (Encodable.encode mv.1.1) (Encodable.encode mv.1.2))
        (Nat.pair (Encodable.encode mv.2.1) (Encodable.encode mv.2.2)) := rfl

@[simp] theorem decodeMoveOne_encodeMoveOne
    (mv : (List Bool × List Bool) × (List Bool × List Bool)) :
    decodeMoveOne (encodeMoveOne mv) = mv := by
  simp [decodeMoveOne, encodeMoveOne, List.ofNatBool_encode]

/-- Two finite binary strings `u, v : List Bool` are **incompatible** if neither is a prefix of
the other. -/
def Incompat (u v : List Bool) : Prop := ¬ (u <+: v) ∧ ¬ (v <+: u)

/-- Definitional unfolding of `Incompat`. -/
theorem incompat_def (u v : List Bool) : Incompat u v = (¬ (u <+: v) ∧ ¬ (v <+: u)) := rfl

/-- String incompatibility on `List Bool` is decidable. -/
instance instDecidableIncompat (u v : List Bool) : Decidable (Incompat u v) :=
  inferInstanceAs (Decidable (¬ (u <+: v) ∧ ¬ (v <+: u)))

theorem Incompat.symm {u v : List Bool} (h : Incompat u v) : Incompat v u := ⟨h.2, h.1⟩

private lemma incompat_length_lt_of_prefix {u v₀ v₁ : List Bool}
    (h₀ : u <+: v₀) (h₁ : u <+: v₁) (hin : Incompat v₀ v₁) :
    u.length < v₀.length ∧ u.length < v₁.length :=
  ⟨lt_of_le_of_ne h₀.length_le fun hlen ↦ hin.1 (h₀.eq_of_length hlen ▸ h₁),
   lt_of_le_of_ne h₁.length_le fun hlen ↦ hin.2 (h₁.eq_of_length hlen ▸ h₀)⟩

private lemma not_incompat_of_seqPrefix_eq {x : ℕ → Bool} {u v : List Bool}
    (hu : seqPrefix x u.length = u) (hv : seqPrefix x v.length = v) : ¬ Incompat u v := by
  rcases le_total u.length v.length with hle | hle
  · exact fun h ↦ h.1 (hu ▸ hv ▸ seqPrefix_prefix_of_le x hle)
  · exact fun h ↦ h.2 (hu ▸ hv ▸ seqPrefix_prefix_of_le x hle)

private lemma exists_incompat_seqPrefix {u v : ℕ → Bool} (huv : u ≠ v) (L : ℕ) :
    ∃ n ≥ L, Incompat (seqPrefix u n) (seqPrefix v n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
  refine ⟨max L (i + 1), le_max_left _ _, ?_⟩
  have hneq : seqPrefix u (max L (i + 1)) ≠ seqPrefix v (max L (i + 1)) := fun h ↦ by
    have hget := congrArg (fun l : List Bool ↦ l[i]?) h
    rw [List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by simp),
      Option.some.injEq, getElem_seqPrefix, getElem_seqPrefix] at hget
    exact hi hget
  exact ⟨fun hp ↦ hneq (hp.eq_of_length (by simp)),
    fun hp ↦ hneq (hp.eq_of_length (by simp)).symm⟩

/-- The pair `(σ_b, τ_b)` selected from Player I's move `m` by Player II's response `r`,
picking the first pair when `r % 2 = 0` and the second pair when `r % 2 = 1`. -/
def chosenPair (m r : ℕ) : List Bool × List Bool :=
  if r % 2 = 1 then (decodeMoveOne m).2 else (decodeMoveOne m).1

/-- Definitional unfolding of `chosenPair`. -/
theorem chosenPair_def (m r : ℕ) :
    chosenPair m r = if r % 2 = 1 then (decodeMoveOne m).2 else (decodeMoveOne m).1 := rfl

/-- The pair `(σ^n_{b_n}, τ^n_{b_n})` chosen at round `n` of a play `p : ℕ → ℕ`. -/
def babySoleckiPair (p : ℕ → ℕ) (n : ℕ) : List Bool × List Bool :=
  chosenPair (p (2 * n)) (p (2 * n + 1))

/-- Definitional unfolding of `babySoleckiPair`. -/
theorem babySoleckiPair_def (p : ℕ → ℕ) (n : ℕ) :
    babySoleckiPair p n = chosenPair (p (2 * n)) (p (2 * n + 1)) := rfl

/-- Legality of Player I's move at round `n` of play `p : ℕ → ℕ` (`main.tex:1224–1228`):
both coordinates of the two pairs are incompatible, and for `n = m + 1`, both pairs extend
`babySoleckiPair p m`. -/
def LegalMoveOne (p : ℕ → ℕ) (n : ℕ) : Prop :=
  let mv := decodeMoveOne (p (2 * n))
  Incompat mv.1.1 mv.2.1 ∧ Incompat mv.1.2 mv.2.2 ∧
    match n with
    | 0 => True
    | m + 1 =>
      let prev := babySoleckiPair p m
      prev.1 <+: mv.1.1 ∧ prev.1 <+: mv.2.1 ∧ prev.2 <+: mv.1.2 ∧ prev.2 <+: mv.2.2

/-- Definitional unfolding of `LegalMoveOne`. -/
theorem legalMoveOne_def (p : ℕ → ℕ) (n : ℕ) :
    LegalMoveOne p n =
      (let mv := decodeMoveOne (p (2 * n))
       Incompat mv.1.1 mv.2.1 ∧ Incompat mv.1.2 mv.2.2 ∧
         match n with
         | 0 => True
         | m + 1 =>
           let prev := babySoleckiPair p m
           prev.1 <+: mv.1.1 ∧ prev.1 <+: mv.2.1 ∧ prev.2 <+: mv.1.2 ∧ prev.2 <+: mv.2.2) := rfl

private lemma succ_le_length_babySoleckiPair {p : ℕ → ℕ} (hp : ∀ n, LegalMoveOne p n) :
    ∀ n : ℕ, n + 1 ≤ (babySoleckiPair p n).1.length ∧ n + 1 ≤ (babySoleckiPair p n).2.length
  | 0 => by
    obtain ⟨h1, h2, _⟩ := hp 0
    have hl1 := incompat_length_lt_of_prefix List.nil_prefix List.nil_prefix h1
    have hl2 := incompat_length_lt_of_prefix List.nil_prefix List.nil_prefix h2
    simp only [List.length_nil] at hl1 hl2
    unfold babySoleckiPair chosenPair
    split_ifs
    · exact ⟨hl1.2, hl2.2⟩
    · exact ⟨hl1.1, hl2.1⟩
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := succ_le_length_babySoleckiPair hp m
    obtain ⟨h1, h2, hp10, hp11, hp20, hp21⟩ := hp (m + 1)
    have hl1 := incompat_length_lt_of_prefix hp10 hp11 h1
    have hl2 := incompat_length_lt_of_prefix hp20 hp21 h2
    change m + 2 ≤ (chosenPair (p (2 * (m + 1))) (p (2 * (m + 1) + 1))).1.length ∧
      m + 2 ≤ (chosenPair (p (2 * (m + 1))) (p (2 * (m + 1) + 1))).2.length
    unfold chosenPair
    split_ifs <;> exact ⟨by omega, by omega⟩

private lemma babySoleckiPair_prefix_of_le {p : ℕ → ℕ} (hp : ∀ n, LegalMoveOne p n)
    {j n : ℕ} (hjn : j ≤ n) :
    (babySoleckiPair p j).1 <+: (babySoleckiPair p n).1 ∧
      (babySoleckiPair p j).2 <+: (babySoleckiPair p n).2 := by
  induction n, hjn using Nat.le_induction with
  | base => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | succ m _ ih =>
    obtain ⟨_, _, hp10, hp11, hp20, hp21⟩ := hp (m + 1)
    have hstep : (babySoleckiPair p m).1 <+: (babySoleckiPair p (m + 1)).1 ∧
        (babySoleckiPair p m).2 <+: (babySoleckiPair p (m + 1)).2 := by
      change (babySoleckiPair p m).1 <+: (chosenPair (p (2 * (m + 1))) (p (2 * (m + 1) + 1))).1 ∧
        (babySoleckiPair p m).2 <+: (chosenPair (p (2 * (m + 1))) (p (2 * (m + 1) + 1))).2
      unfold chosenPair
      split_ifs
      · exact ⟨hp11, hp21⟩
      · exact ⟨hp10, hp20⟩
    exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

/-- The first limit real $x = \bigcup_{i \in \mathbb{N}} \sigma^i_{b_i}$ extracted from a play
`p : ℕ → ℕ`, taking bit `k` from round `k`'s chosen string (defaulting to `false` if too short). -/
def babySoleckiX (p : ℕ → ℕ) (k : ℕ) : Bool :=
  (babySoleckiPair p k).1[k]?.getD false

/-- Definitional unfolding of `babySoleckiX`. -/
theorem babySoleckiX_def (p : ℕ → ℕ) :
    babySoleckiX p = fun k ↦ (babySoleckiPair p k).1[k]?.getD false := rfl

/-- The second limit real $y = \bigcup_{i \in \mathbb{N}} \tau^i_{b_i}$ extracted from a play
`p : ℕ → ℕ`, taking bit `k` from round `k`'s chosen string (defaulting to `false` if too short). -/
def babySoleckiY (p : ℕ → ℕ) (k : ℕ) : Bool :=
  (babySoleckiPair p k).2[k]?.getD false

/-- Definitional unfolding of `babySoleckiY`. -/
theorem babySoleckiY_def (p : ℕ → ℕ) :
    babySoleckiY p = fun k ↦ (babySoleckiPair p k).2[k]?.getD false := rfl

private lemma seqPrefix_babySoleckiY_eq {p : ℕ → ℕ} (hp : ∀ n, LegalMoveOne p n) (n : ℕ) :
    seqPrefix (babySoleckiY p) (babySoleckiPair p n).2.length = (babySoleckiPair p n).2 := by
  rw [seqPrefix_eq_iff]
  intro k hk
  have hk_lt : k < (babySoleckiPair p k).2.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (succ_le_length_babySoleckiPair hp k).2
  rw [show babySoleckiY p k = (babySoleckiPair p k).2[k] by
    simp [babySoleckiY, List.getElem?_eq_getElem hk_lt]]
  rcases le_total k n with hkn | hnk
  · exact (babySoleckiPair_prefix_of_le hp hkn).2.getElem hk_lt
  · exact ((babySoleckiPair_prefix_of_le hp hnk).2.getElem hk).symm

private lemma babySolecki_eq_of_forall_seqPrefix {p : ℕ → ℕ} {x y : ℕ → Bool}
    (hp : ∀ n, LegalMoveOne p n)
    (hx : ∀ n, seqPrefix x (babySoleckiPair p n).1.length = (babySoleckiPair p n).1)
    (hy : ∀ n, seqPrefix y (babySoleckiPair p n).2.length = (babySoleckiPair p n).2) :
    babySoleckiX p = x ∧ babySoleckiY p = y := by
  constructor <;> funext k
  · have hk : k < (babySoleckiPair p k).1.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (succ_le_length_babySoleckiPair hp k).1
    have h1 : babySoleckiX p k = (babySoleckiPair p k).1[k] := by
      simp [babySoleckiX, List.getElem?_eq_getElem hk]
    exact h1.trans (seqPrefix_eq_iff.mp (hx k) k hk).symm
  · have hk : k < (babySoleckiPair p k).2.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (succ_le_length_babySoleckiPair hp k).2
    have h1 : babySoleckiY p k = (babySoleckiPair p k).2[k] := by
      simp [babySoleckiY, List.getElem?_eq_getElem hk]
    exact h1.trans (seqPrefix_eq_iff.mp (hy k) k hk).symm

/-- `babySoleckiX : (ℕ → ℕ) → (ℕ → Bool)` is continuous. -/
theorem continuous_babySoleckiX : Continuous babySoleckiX :=
  continuous_pi fun k ↦ by
    change Continuous ((fun q : ℕ × ℕ ↦ (chosenPair q.1 q.2).1[k]?.getD false) ∘
      fun p : ℕ → ℕ ↦ (p (2 * k), p (2 * k + 1)))
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (2 * k)).prodMk (continuous_apply (2 * k + 1)))

/-- `babySoleckiY : (ℕ → ℕ) → (ℕ → Bool)` is continuous. -/
theorem continuous_babySoleckiY : Continuous babySoleckiY :=
  continuous_pi fun k ↦ by
    change Continuous ((fun q : ℕ × ℕ ↦ (chosenPair q.1 q.2).2[k]?.getD false) ∘
      fun p : ℕ → ℕ ↦ (p (2 * k), p (2 * k + 1)))
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (2 * k)).prodMk (continuous_apply (2 * k + 1)))

/-- Payoff set for Player I in the unfolded perfect-set game for `f : 2^ω → 2^ω`
(`main.tex:1230–1231`): all moves of Player I are legal and `f x = y`. -/
def babySoleckiPayoff (f : (ℕ → Bool) → (ℕ → Bool)) : Set (ℕ → ℕ) :=
  {p : ℕ → ℕ | (∀ n, LegalMoveOne p n) ∧ f (babySoleckiX p) = babySoleckiY p}

/-- Definitional unfolding of `babySoleckiPayoff`. -/
theorem babySoleckiPayoff_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    babySoleckiPayoff f =
      {p : ℕ → ℕ | (∀ n, LegalMoveOne p n) ∧ f (babySoleckiX p) = babySoleckiY p} := rfl

/-- The set of plays in which all of Player I's moves are legal is closed in Baire space. -/
theorem isClosed_legalMoves : IsClosed {p : ℕ → ℕ | ∀ n, LegalMoveOne p n} := by
  have hEq : {p : ℕ → ℕ | ∀ n, LegalMoveOne p n} =
      ⋂ n : ℕ, {p : ℕ → ℕ | LegalMoveOne p n} := by
    ext p; simp
  rw [hEq]
  refine isClosed_iInter fun n ↦ ?_
  cases n with
  | zero =>
    have h0 : {p : ℕ → ℕ | LegalMoveOne p 0} =
        (fun p : ℕ → ℕ ↦ p 0) ⁻¹'
          {m : ℕ | Incompat (decodeMoveOne m).1.1 (decodeMoveOne m).2.1 ∧
            Incompat (decodeMoveOne m).1.2 (decodeMoveOne m).2.2} := by
      ext p; simp [LegalMoveOne]
    rw [h0]
    exact (isClosed_discrete _).preimage (continuous_apply 0)
  | succ m =>
    have hs : {p : ℕ → ℕ | LegalMoveOne p (m + 1)} =
        (fun p : ℕ → ℕ ↦ (p (2 * m), p (2 * m + 1), p (2 * (m + 1)))) ⁻¹'
          {t : ℕ × ℕ × ℕ |
            let mv := decodeMoveOne t.2.2
            let prev := chosenPair t.1 t.2.1
            Incompat mv.1.1 mv.2.1 ∧ Incompat mv.1.2 mv.2.2 ∧
              prev.1 <+: mv.1.1 ∧ prev.1 <+: mv.2.1 ∧
              prev.2 <+: mv.1.2 ∧ prev.2 <+: mv.2.2} := by
      ext p; simp [LegalMoveOne, babySoleckiPair]
    rw [hs]
    exact (isClosed_discrete _).preimage
      ((continuous_apply (2 * m)).prodMk
        ((continuous_apply (2 * m + 1)).prodMk (continuous_apply (2 * (m + 1)))))

/-- For every Borel measurable `f : 2^ω → 2^ω`, `babySoleckiPayoff f` is Borel in Baire space. -/
theorem measurableSet_babySoleckiPayoff {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) :
    MeasurableSet (babySoleckiPayoff f) :=
  isClosed_legalMoves.measurableSet.inter
    (measurableSet_eq_fun (hf.comp continuous_babySoleckiX.measurable)
      continuous_babySoleckiY.measurable)

/-- For every projective `f : 2^ω → 2^ω`, `babySoleckiPayoff f` is projective in Baire space. -/
theorem isProjectiveSet_babySoleckiPayoff {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) : IsProjectiveSet (babySoleckiPayoff f) := by
  rcases hf with ⟨n, hn, hGn⟩
  have hEq : babySoleckiPayoff f =
      {p : ℕ → ℕ | ∀ n, LegalMoveOne p n} ∩
        (fun p : ℕ → ℕ ↦ (babySoleckiX p, babySoleckiY p)) ⁻¹'
          {q : (ℕ → Bool) × (ℕ → Bool) | f q.1 = q.2} := rfl
  rw [hEq]
  exact ⟨n, hn, (isClosed_legalMoves.isProjectiveSigma_one.mono hn).inter
    (hGn.preimage (continuous_babySoleckiX.prodMk continuous_babySoleckiY))⟩

/-! ### Case 1: Player I has a winning strategy (`main.tex:1234–1236`) -/

private lemma continuous_playAgainstOne_bool (γ : PlayerOneStrategy ℕ) :
    Continuous (fun b : ℕ → Bool ↦ playAgainstOne γ (fun n ↦ Bool.toNat (b n))) := by
  refine continuous_pi fun r ↦ continuous_iff_continuousAt.mpr fun b ↦ ?_
  rw [ContinuousAt, nhds_discrete (α := ℕ), Filter.tendsto_pure]
  refine Filter.mem_of_superset
    ((isOpen_wordCylinder (seqPrefix b (r + 1))).mem_nhds (self_mem_wordCylinder_seqPrefix b _))
    fun b' hb' ↦ ?_
  have hagree : ∀ i < r + 1, b' i = b i := fun i hi ↦ by
    have hi' : i < (seqPrefix b (r + 1)).length := by simpa using hi
    exact (mem_wordCylinder_iff.mp hb' i hi').trans (getElem_seqPrefix b (r + 1) i hi')
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · exact playAgainstOne_two_mul_congr γ fun i hi ↦ congrArg Bool.toNat (hagree i (by omega))
  · simpa using congrArg Bool.toNat (hagree k (by omega))

private theorem continuousReducible_of_isWinningOne {f : (ℕ → Bool) → (ℕ → Bool)}
    {γ : PlayerOneStrategy ℕ} (hγ : IsWinningOne (babySoleckiPayoff f) γ) :
    ContinuousReducible id f := by
  let playOne : (ℕ → Bool) → (ℕ → ℕ) := fun b ↦ playAgainstOne γ (fun n ↦ Bool.toNat (b n))
  let φ : (ℕ → Bool) → (ℕ → Bool) := fun b ↦ babySoleckiX (playOne b)
  let h : (ℕ → Bool) → (ℕ → Bool) := fun b ↦ babySoleckiY (playOne b)
  have hwin : ∀ b, (∀ n, LegalMoveOne (playOne b) n) ∧ f (φ b) = h b :=
    fun b ↦ hγ (followsOne_playAgainstOne γ (fun n ↦ Bool.toNat (b n)))
  have hcomp_eq : f ∘ φ = h := funext fun b ↦ (hwin b).2
  have hcont_play := continuous_playAgainstOne_bool γ
  have hφ : Continuous φ := continuous_babySoleckiX.comp hcont_play
  have hh : Continuous h := continuous_babySoleckiY.comp hcont_play
  have hinj_h : Function.Injective h := by
    classical
    intro b₁ b₂ hEq
    by_contra hne
    have hex : ∃ n, b₁ n ≠ b₂ n := Function.ne_iff.mp hne
    let n := Nat.find hex
    have hlt : ∀ i < n, Bool.toNat (b₁ i) = Bool.toNat (b₂ i) :=
      fun i hi ↦ congrArg Bool.toNat (not_not.mp (Nat.find_min hex hi))
    have hm : playOne b₁ (2 * n) = playOne b₂ (2 * n) := playAgainstOne_two_mul_congr γ hlt
    have hincomp : Incompat (decodeMoveOne (playOne b₁ (2 * n))).1.2
        (decodeMoveOne (playOne b₁ (2 * n))).2.2 := ((hwin b₁).1 n).2.1
    have hEq' : babySoleckiY (playOne b₁) = babySoleckiY (playOne b₂) := hEq
    have hnot : ¬ Incompat (babySoleckiPair (playOne b₁) n).2
        (babySoleckiPair (playOne b₂) n).2 :=
      not_incompat_of_seqPrefix_eq (seqPrefix_babySoleckiY_eq (hwin b₁).1 n)
        (hEq' ▸ seqPrefix_babySoleckiY_eq (hwin b₂).1 n)
    simp only [babySoleckiPair, chosenPair, playOne, playAgainstOne_two_mul_add_one, ← hm] at hnot
    cases hb₁ : b₁ n <;> cases hb₂ : b₂ n
    · exact Nat.find_spec hex (hb₁.trans hb₂.symm)
    · simp only [hb₁, hb₂, Bool.toNat_false, Bool.toNat_true, Nat.zero_mod, Nat.one_mod] at hnot
      exact hnot hincomp
    · simp only [hb₁, hb₂, Bool.toNat_false, Bool.toNat_true, Nat.zero_mod, Nat.one_mod] at hnot
      exact hnot hincomp.symm
    · exact Nat.find_spec hex (hb₁.trans hb₂.symm)
  exact continuousReducible_id_of_continuous_injective_comp hφ (hcomp_eq ▸ hh) (hcomp_eq ▸ hinj_h)

/-! ### Case 2: Player II has a winning strategy (`main.tex:1237–1255`) -/

private def extendOddHistory (pos : EvenHistory ℕ) (m : ℕ) : OddHistory ℕ :=
  ⟨pos.1 ++ [m], let ⟨k, hk⟩ := pos.2; ⟨k, by simp [hk, two_mul]⟩⟩

private def extendRoundHistory (pos : EvenHistory ℕ) (m r : ℕ) : EvenHistory ℕ :=
  ⟨pos.1 ++ [m, r], let ⟨k, hk⟩ := pos.2; ⟨k + 1, by simp [hk]; omega⟩⟩

private def lastChosenPair (pos : EvenHistory ℕ) : List Bool × List Bool :=
  if h : 2 ≤ pos.1.length then
    chosenPair (pos.1[pos.1.length - 2]'(by omega)) (pos.1[pos.1.length - 1]'(by omega))
  else
    ([], [])

private lemma lastChosenPair_extendRound (pos : EvenHistory ℕ) (m r : ℕ) :
    lastChosenPair (extendRoundHistory pos m r) = chosenPair m r := by
  simp only [lastChosenPair, extendRoundHistory, List.length_append, List.length_cons,
    List.length_nil]
  have h2 : 2 ≤ pos.1.length + (0 + 1 + 1) := by omega
  rw [dite_eq_left h2]
  have ha : (pos.1 ++ [m, r])[pos.1.length + (0 + 1 + 1) - 2]'(by simp) = m := by
    rw [List.getElem_append_right (by omega)]; simp
  have hb : (pos.1 ++ [m, r])[pos.1.length + (0 + 1 + 1) - 1]'(by simp) = r := by
    rw [List.getElem_append_right (by omega)]; simp
  rw [ha, hb]

private def IsLegalNextMove (pos : EvenHistory ℕ) (m : ℕ) : Prop :=
  let mv := decodeMoveOne m
  let prev := lastChosenPair pos
  Incompat mv.1.1 mv.2.1 ∧ Incompat mv.1.2 mv.2.2 ∧
    prev.1 <+: mv.1.1 ∧ prev.1 <+: mv.2.1 ∧ prev.2 <+: mv.1.2 ∧ prev.2 <+: mv.2.2

private lemma isLegalNextMove_seqPrefix_iff (p : ℕ → ℕ) (n : ℕ) :
    IsLegalNextMove ⟨seqPrefix p (2 * n), even_length_seqPrefix_two_mul p n⟩ (p (2 * n)) ↔
      LegalMoveOne p n := by
  cases n with
  | zero => simp [IsLegalNextMove, LegalMoveOne, lastChosenPair]
  | succ m =>
    have hlast : lastChosenPair ⟨seqPrefix p (2 * (m + 1)),
        even_length_seqPrefix_two_mul p (m + 1)⟩ = babySoleckiPair p m := by
      simp only [lastChosenPair, length_seqPrefix, babySoleckiPair]
      rw [dite_eq_left (by omega)]
      simp only [getElem_seqPrefix]
      congr 2
    simp [IsLegalNextMove, LegalMoveOne, hlast]

private inductive PosConsistent (η : PlayerTwoStrategy ℕ) (x y : ℕ → Bool) :
    EvenHistory ℕ → Prop
  | nil : PosConsistent η x y ⟨[], by simp⟩
  | step {pos : EvenHistory ℕ} {m : ℕ} (h : PosConsistent η x y pos)
      (hleg : IsLegalNextMove pos m)
      (hx : seqPrefix x (chosenPair m (η (extendOddHistory pos m))).1.length =
        (chosenPair m (η (extendOddHistory pos m))).1)
      (hy : seqPrefix y (chosenPair m (η (extendOddHistory pos m))).2.length =
        (chosenPair m (η (extendOddHistory pos m))).2) :
      PosConsistent η x y (extendRoundHistory pos m (η (extendOddHistory pos m)))

private lemma posConsistent_lastChosenPair {η : PlayerTwoStrategy ℕ} {x y : ℕ → Bool}
    {pos : EvenHistory ℕ} (h : PosConsistent η x y pos) :
    seqPrefix x (lastChosenPair pos).1.length = (lastChosenPair pos).1 ∧
      seqPrefix y (lastChosenPair pos).2.length = (lastChosenPair pos).2 := by
  cases h with
  | nil => simp [lastChosenPair]
  | step _ _ hx hy => simpa [lastChosenPair_extendRound] using ⟨hx, hy⟩

private def Avoids (f : (ℕ → Bool) → (ℕ → Bool)) (η : PlayerTwoStrategy ℕ) (pos : EvenHistory ℕ)
    (y : ℕ → Bool) : Prop :=
  ∃ x : ℕ → Bool, f x = y ∧ PosConsistent η x y pos ∧
    ∀ m : ℕ, IsLegalNextMove pos m →
      let c := chosenPair m (η (extendOddHistory pos m))
      ¬ (seqPrefix x c.1.length = c.1 ∧ seqPrefix y c.2.length = c.2)

private lemma subsingleton_avoids (f : (ℕ → Bool) → (ℕ → Bool)) (η : PlayerTwoStrategy ℕ)
    (pos : EvenHistory ℕ) : {y : ℕ → Bool | Avoids f η pos y}.Subsingleton := by
  intro y₁ hy₁ y₂ hy₂
  by_contra hne
  rcases hy₁ with ⟨x₁, hfx₁, hcon₁, hav₁⟩
  rcases hy₂ with ⟨x₂, hfx₂, hcon₂, hav₂⟩
  have hne_x : x₁ ≠ x₂ := fun h ↦ hne (hfx₁.symm.trans ((congrArg f h).trans hfx₂))
  let prev := lastChosenPair pos
  obtain ⟨Lx, hLx, hσ_inc⟩ := exists_incompat_seqPrefix hne_x prev.1.length
  obtain ⟨Ly, hLy, hτ_inc⟩ := exists_incompat_seqPrefix hne prev.2.length
  let σ₁ := seqPrefix x₁ Lx
  let σ₂ := seqPrefix x₂ Lx
  let τ₁ := seqPrefix y₁ Ly
  let τ₂ := seqPrefix y₂ Ly
  let m := encodeMoveOne ((σ₁, τ₁), (σ₂, τ₂))
  have hm_leg : IsLegalNextMove pos m := by
    refine ⟨by simpa [m] using hσ_inc, by simpa [m] using hτ_inc, ?_, ?_, ?_, ?_⟩
    · simpa [m, prev, σ₁, (posConsistent_lastChosenPair hcon₁).1] using
        seqPrefix_prefix_of_le x₁ hLx
    · simpa [m, prev, σ₂, (posConsistent_lastChosenPair hcon₂).1] using
        seqPrefix_prefix_of_le x₂ hLx
    · simpa [m, prev, τ₁, (posConsistent_lastChosenPair hcon₁).2] using
        seqPrefix_prefix_of_le y₁ hLy
    · simpa [m, prev, τ₂, (posConsistent_lastChosenPair hcon₂).2] using
        seqPrefix_prefix_of_le y₂ hLy
  by_cases hr : η (extendOddHistory pos m) % 2 = 1
  · exact hav₂ m hm_leg (by simp [chosenPair, hr, m, σ₂, τ₂])
  · exact hav₁ m hm_leg (by simp [chosenPair, hr, m, σ₁, τ₁])

private lemma exists_avoids_of_isWinningTwo {f : (ℕ → Bool) → (ℕ → Bool)}
    {η : PlayerTwoStrategy ℕ} (hη : IsWinningTwo (babySoleckiPayoff f) η)
    {y : ℕ → Bool} (hy : y ∈ Set.range f) : ∃ pos : EvenHistory ℕ, Avoids f η pos y := by
  classical
  obtain ⟨x, rfl⟩ := hy
  by_contra hnot
  have hstep : ∀ st : {pos : EvenHistory ℕ // PosConsistent η x (f x) pos},
      ∃ m : ℕ, IsLegalNextMove st.1 m ∧
        seqPrefix x (chosenPair m (η (extendOddHistory st.1 m))).1.length =
          (chosenPair m (η (extendOddHistory st.1 m))).1 ∧
        seqPrefix (f x) (chosenPair m (η (extendOddHistory st.1 m))).2.length =
          (chosenPair m (η (extendOddHistory st.1 m))).2 := by
    intro st
    by_contra hnone
    push Not at hnone
    exact hnot ⟨st.1, x, rfl, st.2, fun m hm hboth ↦ hnone m hm hboth.1 hboth.2⟩
  choose nextMove hnext_leg hnext_x hnext_y using hstep
  let stSeq : ℕ → {pos : EvenHistory ℕ // PosConsistent η x (f x) pos} :=
    Nat.rec ⟨⟨[], by simp⟩, PosConsistent.nil⟩ fun _ st ↦
      ⟨extendRoundHistory st.1 (nextMove st) (η (extendOddHistory st.1 (nextMove st))),
        PosConsistent.step st.2 (hnext_leg st) (hnext_x st) (hnext_y st)⟩
  let a : ℕ → ℕ := fun n ↦ nextMove (stSeq n)
  let p : ℕ → ℕ := playAgainstTwo η a
  have hhist : ∀ n : ℕ, (stSeq n).1.1 = seqPrefix p (2 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hodd : (extendOddHistory (stSeq n).1 (a n)).1 = seqPrefix p (2 * n + 1) := by
        simp [extendOddHistory, ih, seqPrefix_succ, p, a]
      have hresp : η (extendOddHistory (stSeq n).1 (a n)) = p (2 * n + 1) := by
        rw [show p (2 * n + 1) = η ⟨seqPrefix p (2 * n + 1),
          odd_length_seqPrefix_two_mul_add_one p n⟩ from playAgainstTwo_two_mul_add_one η a n]
        exact congrArg η (Subtype.ext hodd)
      change (stSeq n).1.1 ++ [a n, η (extendOddHistory (stSeq n).1 (a n))] =
        seqPrefix p (2 * (n + 1))
      rw [hresp, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, seqPrefix_succ, seqPrefix_succ,
        ← ih, show p (2 * n) = a n from playAgainstTwo_two_mul η a n]
      simp
  have hp_leg : ∀ n, LegalMoveOne p n := fun n ↦ by
    rw [← isLegalNextMove_seqPrefix_iff]
    have hsub : (⟨seqPrefix p (2 * n), even_length_seqPrefix_two_mul p n⟩ : EvenHistory ℕ) =
        (stSeq n).1 := Subtype.ext (hhist n).symm
    rw [hsub, show p (2 * n) = a n from playAgainstTwo_two_mul η a n]
    exact hnext_leg (stSeq n)
  have hresp_eq : ∀ n, p (2 * n + 1) = η (extendOddHistory (stSeq n).1 (a n)) := fun n ↦ by
    have hodd : seqPrefix p (2 * n + 1) = (extendOddHistory (stSeq n).1 (a n)).1 := by
      simp [extendOddHistory, hhist n, seqPrefix_succ, p, a]
    rw [show p (2 * n + 1) = η ⟨seqPrefix p (2 * n + 1),
      odd_length_seqPrefix_two_mul_add_one p n⟩ from playAgainstTwo_two_mul_add_one η a n]
    exact congrArg η (Subtype.ext hodd)
  have hpx : ∀ n, seqPrefix x (babySoleckiPair p n).1.length = (babySoleckiPair p n).1 := fun n ↦ by
    have hp0 : p (2 * n) = a n := playAgainstTwo_two_mul η a n
    simpa [babySoleckiPair, hp0, hresp_eq n, a] using hnext_x (stSeq n)
  have hpy : ∀ n, seqPrefix (f x) (babySoleckiPair p n).2.length = (babySoleckiPair p n).2 :=
    fun n ↦ by
      have hp0 : p (2 * n) = a n := playAgainstTwo_two_mul η a n
      simpa [babySoleckiPair, hp0, hresp_eq n, a] using hnext_y (stSeq n)
  obtain ⟨hx_eq, hy_eq⟩ := babySolecki_eq_of_forall_seqPrefix hp_leg hpx hpy
  exact hη (followsTwo_playAgainstTwo η a) ⟨hp_leg, by rw [hx_eq, hy_eq]⟩

private theorem countable_range_of_isWinningTwo {f : (ℕ → Bool) → (ℕ → Bool)}
    {η : PlayerTwoStrategy ℕ} (hη : IsWinningTwo (babySoleckiPayoff f) η) :
    (Set.range f).Countable := by
  refine (Set.countable_iUnion fun pos : EvenHistory ℕ ↦
    (subsingleton_avoids f η pos).countable).mono fun y hy ↦ ?_
  obtain ⟨pos, hpos⟩ := exists_avoids_of_isWinningTwo hη hy
  exact Set.mem_iUnion.mpr ⟨pos, hpos⟩

/-! ### Theorem 4.10: Baby Solecki Dichotomy (`thm:baby_solecki`, `main.tex:1183–1255`) -/

/-- **Baby Solecki Dichotomy** (general determinacy form, Theorem 4.10, `main.tex:1183–1255`):
if the unfolded perfect-set game `babySoleckiPayoff f` is determined, then either
$\mathrm{range}(f)$ is countable or $\mathrm{id} \le_c f$. -/
theorem baby_solecki_of_isDetermined {f : (ℕ → Bool) → (ℕ → Bool)}
    (hdet : IsDetermined (babySoleckiPayoff f)) :
    (Set.range f).Countable ∨ ContinuousReducible id f := by
  rcases hdet with ⟨γ, hγ⟩ | ⟨η, hη⟩
  · exact Or.inr (continuousReducible_of_isWinningOne hγ)
  · exact Or.inl (countable_range_of_isWinningTwo hη)

/-- **Baby Solecki Dichotomy for Borel functions** (Theorem 4.10, `thm:baby_solecki`,
`main.tex:1183–1186`): unconditionally via Martin's Borel determinacy, every Borel measurable
function `f : 2^ω → 2^ω` either has countable range or satisfies $\mathrm{id} \le_c f$. -/
theorem baby_solecki_borel {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) :
    (Set.range f).Countable ∨ ContinuousReducible id f :=
  baby_solecki_of_isDetermined (borel_determinacy (measurableSet_babySoleckiPayoff hf))

/-- **Baby Solecki Dichotomy for projective functions** under Projective Determinacy: every
projective function `f : 2^ω → 2^ω` either has countable range or satisfies
$\mathrm{id} \le_c f$. -/
theorem baby_solecki_projective (hPD : ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) : (Set.range f).Countable ∨ ContinuousReducible id f :=
  baby_solecki_of_isDetermined
    (hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_babySoleckiPayoff hf))

end Papers.arxiv_2305_19646
