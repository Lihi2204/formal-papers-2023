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

public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import Papers.arxiv_2305_19646.PointedTrees
public import Papers.arxiv_2305_19646.BabySolecki
public import Papers.arxiv_2305_19646.BorelQuasiOrders

/-!
# Kihara's Proof of Part 1 of Martin's Conjecture for Order-Preserving Functions

Formalization of Kihara's proof of Part 1 of Martin's Conjecture for Borel and projective
order-preserving functions using the Baby Solecki Dichotomy (Theorem 4.11 and Remark 4.12,
`main.tex:1257–1287`, and the projective remark at `main.tex:1142`) from Patrick Lutz and
Benjamin Siskind, *Part 1 of Martin's Conjecture for order-preserving and measure-preserving
functions* (`arXiv:2305.19646`, JAMS 2024):

- **Core Kihara step** (`main.tex:1272–1282`, Case 2, determinacy-free): if `f : 2^ω → 2^ω` is
  order-preserving with $\mathrm{id} \le_c f$, then $x \le_T b \oplus f(x)$ on a cone; if `f` is
  also measure-preserving, then $f(x)$ absorbs $b$ on a higher cone, yielding `IsAboveIdOnCone f`.
- **General local-determinacy theorem** (`part1_orderPreserving_of_isDetermined`): combines
  Theorem 4.6 (`orderPreserving_const_or_measurePreserving`), the Baby Solecki Dichotomy
  (`baby_solecki_of_isDetermined`), countable-range constancy (`isConstOnCone_of_countable_range`),
  and the core Kihara step.
- **Theorem 4.11 & Remark 4.12** (`main.tex:1261–1286`): Part 1 of Martin's Conjecture holds
  unconditionally under standard Lean axioms for all Borel order-preserving functions
  (`part1_orderPreserving_borel`, `part1_orderPreserving_borel_deg`).
- **Projective Kihara theorem** (`main.tex:1142`): Part 1 of Martin's Conjecture holds for all
  projective order-preserving functions under `Descriptive.ProjectiveDeterminacy` alone, without
  `ProjectiveUniformization` or dependent choice on reals (`part1_orderPreserving_projective`,
  `part1_orderPreserving_projective_deg`).

## Main declarations (in `Papers.arxiv_2305_19646`)
* `exists_oracle_turingLe_join_of_orderPreserving_continuousReducible`,
  `not_isConstOnCone_of_orderPreserving_continuousReducible`,
  `isAboveIdOnCone_of_orderPreserving_measurePreserving_continuousReducible`.
* `isAboveIdOnCone_of_orderPreserving_measurePreserving_of_isDetermined`,
  `part1_orderPreserving_of_isDetermined`.
* `isConstOnCone_iff_inducedDegFun`, `isAboveIdOnCone_iff_inducedDegFun`,
  `isOrderPreserving_iff_monotone_inducedDegFun`.
* `part1_orderPreserving_borel`, `isMeasurePreserving_iff_isAboveIdOnCone_borel`,
  `part1_orderPreserving_borel_deg`, `part1_monotone_deg_of_measurable_rep`.
* `part1_orderPreserving_projective`, `isMeasurePreserving_iff_isAboveIdOnCone_projective`,
  `part1_orderPreserving_projective_deg`, `part1_monotone_deg_of_isProjectiveFun_rep`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 4.3 (`main.tex:1142`): projective Part 1 without uniformization or dependent choice.
  - Section 4.3, Theorem 4.11 & Remark 4.12 (`main.tex:1261–1286`): Borel order-preserving Part 1.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive MeasureTheory Set

/-! ### Core Kihara step (Case 2, `main.tex:1272–1282`) -/

/-- First half of Case 2 in Kihara's proof (`main.tex:1272–1279`, determinacy-free): if
`f : 2^ω → 2^ω` is order-preserving and $\mathrm{id} \le_c f$, then there exist oracles
`a, b : ℕ → Bool` such that $x \le_T b \oplus f(x)$ for every $x \in \mathrm{Cone}(a)$. -/
theorem exists_oracle_turingLe_join_of_orderPreserving_continuousReducible
    {f : (ℕ → Bool) → (ℕ → Bool)} (hop : IsOrderPreserving f)
    (hred : ContinuousReducible id f) :
    ∃ a b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → turingLe x (turingJoin b (f x)) := by
  obtain ⟨φ, ψ, hφ_cont, hψ_cont, hψfφ⟩ := hred
  obtain ⟨a, ha⟩ := exists_isComputableInOn_of_continuousOn hφ_cont.continuousOn
  obtain ⟨b, hb⟩ := exists_isComputableInOn_of_continuousOn hψ_cont
  refine ⟨a, b, fun x hax ↦ ?_⟩
  have hφx_le : turingLe (φ x) x := turingLe_trans (ha.turingLe (Set.mem_univ x))
    (turingJoin_turingLe_iff.mpr ⟨hax, turingLe_refl x⟩)
  have hfφx_le : turingLe (f (φ x)) (f x) := hop hφx_le
  have hx_le : turingLe x (turingJoin b (f (φ x))) := by
    simpa [hψfφ x] using hb.turingLe ⟨x, rfl⟩
  exact turingLe_trans hx_le <| turingJoin_turingLe_iff.mpr
    ⟨turingLe_turingJoin_left b (f x), turingLe_trans hfφx_le (turingLe_turingJoin_right b (f x))⟩

/-- An order-preserving function `f : 2^ω → 2^ω` with $\mathrm{id} \le_c f$ is never constant on
a cone. -/
theorem not_isConstOnCone_of_orderPreserving_continuousReducible
    {f : (ℕ → Bool) → (ℕ → Bool)} (hop : IsOrderPreserving f)
    (hred : ContinuousReducible id f) : ¬ IsConstOnCone f := by
  rintro ⟨c, d, hd⟩
  obtain ⟨a, b, hab⟩ := exists_oracle_turingLe_join_of_orderPreserving_continuousReducible hop hred
  let base : ℕ → Bool := turingJoin (turingJoin a d) (turingJoin b c)
  have hle_j : turingLe base (turingJump base) := turingLe_turingJump base
  have hax : turingLe a (turingJump base) := turingLe_trans
    (turingLe_trans (turingLe_turingJoin_left a d) (turingLe_turingJoin_left _ _)) hle_j
  have hdx : turingLe d (turingJump base) := turingLe_trans
    (turingLe_trans (turingLe_turingJoin_right a d) (turingLe_turingJoin_left _ _)) hle_j
  refine (degT_lt_degT_turingJump base).not_ge <| turingLe_trans (hab _ hax) <|
    turingJoin_turingLe_iff.mpr
      ⟨turingLe_trans (turingLe_turingJoin_left b c) (turingLe_turingJoin_right _ _),
       turingLe_trans (turingEquiv_iff.mp (hd _ hdx)).1
         (turingLe_trans (turingLe_turingJoin_right b c) (turingLe_turingJoin_right _ _))⟩

/-- **Core Kihara step** (Case 2, `main.tex:1272–1282`, determinacy-free): if `f : 2^ω → 2^ω` is
order-preserving, measure-preserving, and satisfies $\mathrm{id} \le_c f$, then `f` is above the
identity on a cone. -/
theorem isAboveIdOnCone_of_orderPreserving_measurePreserving_continuousReducible
    {f : (ℕ → Bool) → (ℕ → Bool)} (hop : IsOrderPreserving f)
    (hmp : IsMeasurePreserving f) (hred : ContinuousReducible id f) :
    IsAboveIdOnCone f := by
  obtain ⟨a, b, hab⟩ := exists_oracle_turingLe_join_of_orderPreserving_continuousReducible hop hred
  obtain ⟨c, hc⟩ := hmp b
  refine ⟨turingJoin a c, fun x hx ↦ ?_⟩
  obtain ⟨hax, hcx⟩ := turingJoin_turingLe_iff.mp hx
  exact turingLe_trans (hab x hax)
    (turingJoin_turingLe_iff.mpr ⟨hc x hcx, turingLe_refl (f x)⟩)

/-! ### General Kihara Theorem (local determinacy form) -/

/-- A function above the identity on a cone is never constant on a cone. -/
theorem IsAboveIdOnCone.not_isConstOnCone {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsAboveIdOnCone f) : ¬ IsConstOnCone f :=
  hf.isMeasurePreserving.not_isConstOnCone

/-- Measure-preserving branch of Kihara's argument under local determinacy: an order-preserving,
measure-preserving `f : 2^ω → 2^ω` with determined fiber Martin games and Baby Solecki game is
above the identity on a cone. -/
theorem isAboveIdOnCone_of_orderPreserving_measurePreserving_of_isDetermined
    {f : (ℕ → Bool) → (ℕ → Bool)} (hop : IsOrderPreserving f) (hmp : IsMeasurePreserving f)
    (hfib : ∀ y ∈ Set.range f, Descriptive.IsDetermined (martinPointedPayoff (f ⁻¹' {y})))
    (hbs : Descriptive.IsDetermined (babySoleckiPayoff f)) :
    IsAboveIdOnCone f := by
  rcases baby_solecki_of_isDetermined hbs with hcnt | hred
  · exact (hmp.not_isConstOnCone
      (isConstOnCone_of_countable_range hop.isTuringInvariant hcnt hfib)).elim
  · exact isAboveIdOnCone_of_orderPreserving_measurePreserving_continuousReducible hop hmp hred

/-- **General Kihara Theorem** (local-determinacy form of Theorem 4.11 & Remark 4.12,
`main.tex:1261–1286`): an order-preserving `f : 2^ω → 2^ω` whose range satisfies the perfect-set
dichotomy and whose fiber Martin games and Baby Solecki game are determined is either constant on
a cone or above the identity on a cone. -/
theorem part1_orderPreserving_of_isDetermined {f : (ℕ → Bool) → (ℕ → Bool)}
    (hop : IsOrderPreserving f)
    (hperf : (Set.range f).Countable ∨ ∃ P ⊆ Set.range f, Perfect P ∧ P.Nonempty)
    (hfib : ∀ y ∈ Set.range f, Descriptive.IsDetermined (martinPointedPayoff (f ⁻¹' {y})))
    (hbs : Descriptive.IsDetermined (babySoleckiPayoff f)) :
    IsConstOnCone f ∨ IsAboveIdOnCone f := by
  rcases orderPreserving_const_or_measurePreserving hop hperf hfib with hconst | hmp
  · exact Or.inl hconst
  · rcases baby_solecki_of_isDetermined hbs with hcnt | hred
    · exact Or.inl (isConstOnCone_of_countable_range hop.isTuringInvariant hcnt hfib)
    · exact Or.inr
        (isAboveIdOnCone_of_orderPreserving_measurePreserving_continuousReducible hop hmp hred)

/-! ### Degree-level bridges on `TotalTuringDegree` -/

/-- `f` is constant on a Turing cone iff `inducedDegFun f` is constant on a degree cone. -/
theorem isConstOnCone_iff_inducedDegFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) :
    IsConstOnCone f ↔
      ∃ c d : TotalTuringDegree, ∀ e ∈ degCone d, inducedDegFun f e = c :=
  ⟨fun ⟨c, a, ha⟩ ↦ ⟨degT c, degT a, fun e he ↦ by
      obtain ⟨x, rfl⟩ := degT_surjective e; rw [inducedDegFun_degT hinv x]; exact ha x he⟩,
   fun ⟨c, d, hd⟩ ↦ by
      obtain ⟨c₀, rfl⟩ := degT_surjective c; obtain ⟨a, rfl⟩ := degT_surjective d
      exact ⟨c₀, a, fun x hax ↦ by
        rw [turingEquiv_def, ← inducedDegFun_degT hinv x]; exact hd (degT x) hax⟩⟩

/-- `f` is above the identity on a Turing cone iff `e ≤ inducedDegFun f e` on a degree cone. -/
theorem isAboveIdOnCone_iff_inducedDegFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) :
    IsAboveIdOnCone f ↔
      ∃ d : TotalTuringDegree, ∀ e ∈ degCone d, e ≤ inducedDegFun f e :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨degT a, fun e he ↦ by
      obtain ⟨x, rfl⟩ := degT_surjective e; rw [inducedDegFun_degT hinv x]; exact ha x he⟩,
   fun ⟨d, hd⟩ ↦ by
      obtain ⟨a, rfl⟩ := degT_surjective d
      exact ⟨a, fun x hax ↦ by
        rw [turingLe_def, id_eq, ← inducedDegFun_degT hinv x]; exact hd (degT x) hax⟩⟩

/-- A Turing-invariant `f` is order-preserving iff `inducedDegFun f` is monotone. -/
theorem isOrderPreserving_iff_monotone_inducedDegFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) :
    IsOrderPreserving f ↔ Monotone (inducedDegFun f) :=
  ⟨fun hop d₁ d₂ hle ↦ by
      obtain ⟨x₁, rfl⟩ := degT_surjective d₁; obtain ⟨x₂, rfl⟩ := degT_surjective d₂
      rw [inducedDegFun_degT hinv x₁, inducedDegFun_degT hinv x₂]; exact hop hle,
   fun hmono x y hxy ↦ by
      rw [turingLe_def, ← inducedDegFun_degT hinv x, ← inducedDegFun_degT hinv y]
      exact hmono hxy⟩

private theorem isOrderPreserving_and_inducedDegFun_of_rep
    {F : TotalTuringDegree → TotalTuringDegree} (hF : Monotone F)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hrep : ∀ x : ℕ → Bool, degT (f x) = F (degT x)) :
    IsOrderPreserving f ∧ inducedDegFun f = F := by
  have hop : IsOrderPreserving f := fun x y hxy ↦ by
    rw [turingLe_def, hrep x, hrep y]; exact hF hxy
  exact ⟨hop, funext fun e ↦ by
    obtain ⟨x, rfl⟩ := degT_surjective e; rw [inducedDegFun_degT hop.isTuringInvariant x, hrep x]⟩

/-! ### Theorem 4.11 & Remark 4.12: Borel order-preserving functions (`main.tex:1261–1286`) -/

/-- **Theorem 4.11** (`main.tex:1261–1286`, Remark 4.12): Part 1 of Martin's Conjecture holds
unconditionally under standard Lean axioms for every Borel measurable order-preserving function
`f : 2^ω → 2^ω`. -/
theorem part1_orderPreserving_borel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hop : IsOrderPreserving f) :
    IsConstOnCone f ∨ IsAboveIdOnCone f :=
  part1_orderPreserving_of_isDetermined hop
    (countable_or_exists_perfect_subset_of_analyticSet (analyticSet_range_of_measurable hf))
    (fun y _ ↦ borel_determinacy
      (measurableSet_martinPointedPayoff (hf (measurableSet_singleton y))))
    (borel_determinacy (measurableSet_babySoleckiPayoff hf))

/-- Every Borel order-preserving `f : 2^ω → 2^ω` is measure-preserving iff it is above the
identity on a cone (unconditional under standard Lean axioms). -/
theorem isMeasurePreserving_iff_isAboveIdOnCone_borel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hop : IsOrderPreserving f) :
    IsMeasurePreserving f ↔ IsAboveIdOnCone f :=
  ⟨fun hmp ↦ (part1_orderPreserving_borel hf hop).resolve_left hmp.not_isConstOnCone,
   IsAboveIdOnCone.isMeasurePreserving⟩

/-- Degree-level corollary of Theorem 4.11 (`main.tex:1261–1286`) on `TotalTuringDegree`
(unconditional under standard Lean axioms). -/
theorem part1_orderPreserving_borel_deg {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hop : IsOrderPreserving f) :
    (∃ c d : TotalTuringDegree, ∀ e ∈ degCone d, inducedDegFun f e = c) ∨
      (∃ d : TotalTuringDegree, ∀ e ∈ degCone d, e ≤ inducedDegFun f e) :=
  (part1_orderPreserving_borel hf hop).imp
    (isConstOnCone_iff_inducedDegFun hop.isTuringInvariant).mp
    (isAboveIdOnCone_iff_inducedDegFun hop.isTuringInvariant).mp

/-- Degree-level corollary of Theorem 4.11 for any monotone
`F : TotalTuringDegree → TotalTuringDegree` admitting a Borel measurable representative
`f : 2^ω → 2^ω` (unconditional under standard Lean axioms). -/
theorem part1_monotone_deg_of_measurable_rep {F : TotalTuringDegree → TotalTuringDegree}
    (hF : Monotone F) {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f)
    (hrep : ∀ x : ℕ → Bool, degT (f x) = F (degT x)) :
    (∃ c d : TotalTuringDegree, ∀ e ∈ degCone d, F e = c) ∨
      (∃ d : TotalTuringDegree, ∀ e ∈ degCone d, e ≤ F e) := by
  obtain ⟨hop, hind⟩ := isOrderPreserving_and_inducedDegFun_of_rep hF hrep
  simpa [hind] using part1_orderPreserving_borel_deg hf hop

/-! ### Projective Kihara Theorem under `Descriptive.ProjectiveDeterminacy` (`main.tex:1142`) -/

/-- **Projective Kihara Theorem** (`main.tex:1142`): assuming `Descriptive.ProjectiveDeterminacy`
alone (without `ProjectiveUniformization` or dependent choice on reals), every projective
order-preserving `f : 2^ω → 2^ω` is either constant on a cone or above the identity on a cone. -/
theorem part1_orderPreserving_projective (hPD : Descriptive.ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hop : IsOrderPreserving f) :
    IsConstOnCone f ∨ IsAboveIdOnCone f :=
  part1_orderPreserving_of_isDetermined hop
    (countable_or_exists_perfect_subset_of_isProjectiveSet hPD
      (isProjectiveSet_range_of_isProjectiveFun hf))
    (fun y _ ↦ hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff
        (isProjectiveSet_preimage_singleton_of_isProjectiveFun hf y)))
    (hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_babySoleckiPayoff hf))

/-- Under `Descriptive.ProjectiveDeterminacy`, a projective order-preserving `f : 2^ω → 2^ω` is
measure-preserving iff it is above the identity on a cone. -/
theorem isMeasurePreserving_iff_isAboveIdOnCone_projective
    (hPD : Descriptive.ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hop : IsOrderPreserving f) :
    IsMeasurePreserving f ↔ IsAboveIdOnCone f :=
  ⟨fun hmp ↦ (part1_orderPreserving_projective hPD hf hop).resolve_left hmp.not_isConstOnCone,
   IsAboveIdOnCone.isMeasurePreserving⟩

/-- Degree-level corollary of the Projective Kihara Theorem on `TotalTuringDegree` under
`Descriptive.ProjectiveDeterminacy` alone. -/
theorem part1_orderPreserving_projective_deg (hPD : Descriptive.ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hop : IsOrderPreserving f) :
    (∃ c d : TotalTuringDegree, ∀ e ∈ degCone d, inducedDegFun f e = c) ∨
      (∃ d : TotalTuringDegree, ∀ e ∈ degCone d, e ≤ inducedDegFun f e) :=
  (part1_orderPreserving_projective hPD hf hop).imp
    (isConstOnCone_iff_inducedDegFun hop.isTuringInvariant).mp
    (isAboveIdOnCone_iff_inducedDegFun hop.isTuringInvariant).mp

/-- Degree-level corollary of the Projective Kihara Theorem for any monotone
`F : TotalTuringDegree → TotalTuringDegree` admitting a projective representative `f : 2^ω → 2^ω`,
under `Descriptive.ProjectiveDeterminacy` alone. -/
theorem part1_monotone_deg_of_isProjectiveFun_rep (hPD : Descriptive.ProjectiveDeterminacy)
    {F : TotalTuringDegree → TotalTuringDegree} (hF : Monotone F)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    (hrep : ∀ x : ℕ → Bool, degT (f x) = F (degT x)) :
    (∃ c d : TotalTuringDegree, ∀ e ∈ degCone d, F e = c) ∨
      (∃ d : TotalTuringDegree, ∀ e ∈ degCone d, e ≤ F e) := by
  obtain ⟨hop, hind⟩ := isOrderPreserving_and_inducedDegFun_of_rep hF hrep
  simpa [hind] using part1_orderPreserving_projective_deg hPD hf hop

end Papers.arxiv_2305_19646
