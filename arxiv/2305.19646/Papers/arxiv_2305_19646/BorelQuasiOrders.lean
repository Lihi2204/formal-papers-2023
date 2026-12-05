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
public import Papers.arxiv_2305_19646.PerfectSetCoding
public import TauCeti.SetTheory.Descriptive.PerfectSet
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames
public import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy

/-!
# Order-Preserving Functions and Locally Countable Borel Quasi-Orders

Formalization of Section 4.2 (Theorem 4.6 and Remark 4.7) and Section 4.4 (locally countable
Borel quasi-orders, Theorem 4.15, and Corollary 4.16) of Patrick Lutz and Benjamin Siskind,
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024):
- **Section 4.2**: Every order-preserving function $f \colon 2^\omega \to 2^\omega$ is either
  constant on a cone or measure-preserving:
  - General form (`orderPreserving_const_or_measurePreserving`) assuming the perfect-set dichotomy
    for $\mathrm{range}(f)$ and determinacy of the pointed-perfect-tree games for its fibers.
  - Borel form (`orderPreserving_const_or_measurePreserving_borel`, Remark 4.7), proved
    unconditionally under standard Lean axioms via Souslin's perfect set theorem for analytic sets
    and Martin's Borel determinacy.
  - Projective form (`orderPreserving_const_or_measurePreserving_projective`) under
    `Descriptive.ProjectiveDeterminacy`.
- **Section 4.4**: Locally countable Borel quasi-orders, Borel reducibility, universality, and the
  modified Turing reducibility $\le_T^*$ obtained by isolating $0 \in 2^\omega$:
  - Proof that $\le_T^*$ is not Borel reducible to $\le_T$
    (`not_quasiOrderBorelReducible_turingLeStar_turingLe`, Theorem 4.15) unconditionally under
    standard Lean axioms.
  - Proof that $\le_T$ is not a universal locally countable Borel quasi-order
    (`not_isUniversalLocallyCountableBorelQuasiOrder_turingLe`, Corollary 4.16) unconditionally
    under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2305_19646.IsOrderPreserving.isCountablyDirected_range`,
  `Papers.arxiv_2305_19646.isMeasurePreserving_of_isOrderPreserving_isCofinal_range`,
  `Papers.arxiv_2305_19646.isConstOnCone_of_countable_range`.
* `Papers.arxiv_2305_19646.orderPreserving_const_or_measurePreserving`,
  `Papers.arxiv_2305_19646.orderPreserving_const_or_measurePreserving_borel`,
  `Papers.arxiv_2305_19646.orderPreserving_const_or_measurePreserving_projective`.
* `Papers.arxiv_2305_19646.IsBorelQuasiOrder`,
  `Papers.arxiv_2305_19646.IsLocallyCountableQuasiOrder`,
  `Papers.arxiv_2305_19646.QuasiOrderBorelReducible`,
  `Papers.arxiv_2305_19646.IsUniversalLocallyCountableBorelQuasiOrder`,
  `Papers.arxiv_2305_19646.turingLeStar`.
* `Papers.arxiv_2305_19646.not_quasiOrderBorelReducible_turingLeStar_turingLe`,
  `Papers.arxiv_2305_19646.not_isUniversalLocallyCountableBorelQuasiOrder_turingLe`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 4.2: Theorem 4.6 (`thm:op_mp`, `main.tex:1095–1113`), Remark 4.7
    (`rmk:op_mp_borel`, `main.tex:1115–1118`).
  - Section 4.4: Definitions (`main.tex:1297–1312`), $\le_T^*$ (`main.tex:1318–1326`),
    Theorem 4.15 (`main.tex:1328–1336`), Corollary 4.16 (`main.tex:1338–1340`).

## Formalization Notes
In the display at `main.tex:1306`, the right-hand side of the Borel reducibility definition prints
$f(x_1) \le_X f(x_2)$ instead of $f(x_1) \le_Y f(x_2)$; `QuasiOrderBorelReducible` uses the
intended relation $r_Y$ on the codomain $Y$.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive Descriptive.Tree MeasureTheory PiNat Set TopologicalSpace Topology

/-! ### Descriptive-set-theoretic perfect-set helpers on Cantor space -/

/-- The range of a continuous injection `φ : (ℕ → Bool) → X` into a Hausdorff space `X` is a
perfect subset of `X`. -/
theorem perfect_range_of_continuous_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : (ℕ → Bool) → X} (hcont : Continuous φ) (hinj : Function.Injective φ) :
    Perfect (Set.range φ) := by
  refine ⟨(isCompact_range hcont).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x, rfl⟩ U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hU)
  obtain ⟨m, hm⟩ := exists_wordCylinder_seqPrefix_subset hVopen hxV
  let x' : ℕ → Bool := fun k ↦ if k = m then !(x m) else x k
  have hx'_mem : x' ∈ wordCylinder (seqPrefix x m) :=
    mem_wordCylinder_iff.mpr fun k hk ↦ by
      have hkm : k < m := by simpa using hk
      simp [x', hkm.ne]
  have hx'_ne : x' ≠ x := fun h ↦ by
    have hm_eq := congrFun h m
    simp [x'] at hm_eq
  exact ⟨φ x', ⟨hVU (hm hx'_mem), Set.mem_range_self x'⟩, hinj.ne hx'_ne⟩

/-- The range of a Borel measurable function `f : 2^ω → 2^ω` is analytic (`AnalyticSet`). -/
theorem analyticSet_range_of_measurable {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) :
    AnalyticSet (Set.range f) := by
  have hgraph : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  have hEq : Set.range f = Prod.snd '' {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} := by
    ext y
    simp [Set.mem_range, Set.mem_image, Prod.exists]
  rw [hEq]
  exact hgraph.analyticSet.image_snd

/-- Souslin's perfect set theorem on Cantor space: every analytic subset `A ⊆ 2^ω` is either
countable or contains a nonempty perfect subset. -/
theorem countable_or_exists_perfect_subset_of_analyticSet {A : Set (ℕ → Bool)}
    (hA : AnalyticSet A) :
    A.Countable ∨ ∃ P ⊆ A, Perfect P ∧ P.Nonempty := by
  by_cases hcnt : A.Countable
  · exact Or.inl hcnt
  · obtain ⟨φ, hφ_sub, hφ_cont, hφ_inj⟩ := hA.exists_nat_bool_injection_of_not_countable hcnt
    exact Or.inr ⟨Set.range φ, hφ_sub,
      perfect_range_of_continuous_injective hφ_cont hφ_inj, Set.range_nonempty φ⟩

private def baireToCantor (α : ℕ → ℕ) : ℕ → Bool := fun n ↦ decide (α n = 1)

private theorem baireToCantor_cantorToBaire (x : ℕ → Bool) :
    baireToCantor (cantorToBaire x) = x := by
  funext n
  cases h : x n <;> simp [baireToCantor, cantorToBaire_def, h]

private theorem continuous_baireToCantor : Continuous baireToCantor :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m = 1))).comp (continuous_apply n)

/-- The range of a projective function `f : 2^ω → 2^ω` is projective (`IsProjectiveSet`). -/
theorem isProjectiveSet_range_of_isProjectiveFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) : IsProjectiveSet (Set.range f) := by
  rw [isProjectiveFun_def] at hf
  obtain ⟨n, hn, hG⟩ := hf
  have hEq : Set.range f =
      Prod.fst '' (Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2}) := by
    ext y
    simp [Set.mem_range, Set.mem_image, Prod.exists]
  rw [hEq]
  exact ⟨n, hn, (hG.preimage continuous_swap).fst_image_of_polish⟩

/-- Every point fiber `f ⁻¹' {y}` of a projective function `f : 2^ω → 2^ω` is projective. -/
theorem isProjectiveSet_preimage_singleton_of_isProjectiveFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (y : ℕ → Bool) : IsProjectiveSet (f ⁻¹' {y}) := by
  rw [isProjectiveFun_def] at hf
  have hEq : f ⁻¹' {y} =
      (fun x : ℕ → Bool ↦ (x, y)) ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} := by
    ext x; simp
  rw [hEq]
  exact hf.preimage (continuous_id.prodMk continuous_const)

/-- Under `ProjectiveDeterminacy`, every projective subset `A ⊆ 2^ω` is either countable or
contains a nonempty perfect subset. -/
theorem countable_or_exists_perfect_subset_of_isProjectiveSet (hPD : ProjectiveDeterminacy)
    {A : Set (ℕ → Bool)} (hA : IsProjectiveSet A) :
    A.Countable ∨ ∃ P ⊆ A, Perfect P ∧ P.Nonempty := by
  obtain ⟨n, hn, hAn⟩ := hA
  have hclosed : IsClosed (Set.range cantorToBaire) :=
    (continuous_cantorToBaire.isClosedEmbedding cantorToBaire_injective).isClosed_range
  have himg_eq : cantorToBaire '' A = Set.range cantorToBaire ∩ baireToCantor ⁻¹' A := by
    ext α
    constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨Set.mem_range_self x, by simpa [baireToCantor_cantorToBaire] using hxA⟩
    · rintro ⟨⟨x, rfl⟩, hxA⟩
      exact ⟨x, by simpa [baireToCantor_cantorToBaire] using hxA, rfl⟩
  have himg_proj : IsProjectiveSet (cantorToBaire '' A) := by
    rw [himg_eq]
    exact ⟨n, hn, (hclosed.isProjectiveDelta_one.mono hn).1.inter
      (hAn.preimage continuous_baireToCantor)⟩
  rcases hPD.countable_or_exists_cantor_isEmbedding himg_proj with
    ⟨hcnt, -⟩ | ⟨F, hF_emb, hF_range, -⟩
  · exact Or.inl ((hcnt.preimage cantorToBaire_injective).mono (Set.subset_preimage_image _ _))
  · let φ : (ℕ → Bool) → (ℕ → Bool) := baireToCantor ∘ F
    have hφ_cont : Continuous φ := continuous_baireToCantor.comp hF_emb.continuous
    have hφ_sub : Set.range φ ⊆ A := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨a, haA, haEq⟩ := hF_range (Set.mem_range_self u)
      simpa [φ, ← haEq, baireToCantor_cantorToBaire] using haA
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      obtain ⟨a, -, haEq⟩ := hF_range (Set.mem_range_self u)
      obtain ⟨b, -, hbEq⟩ := hF_range (Set.mem_range_self v)
      have hab : a = b := by
        have h1 : φ u = a := by simp [φ, ← haEq, baireToCantor_cantorToBaire]
        have h2 : φ v = b := by simp [φ, ← hbEq, baireToCantor_cantorToBaire]
        exact h1.symm.trans (huv.trans h2)
      exact hF_emb.injective (haEq.symm.trans ((congrArg cantorToBaire hab).trans hbEq))
    exact Or.inr ⟨Set.range φ, hφ_sub,
      perfect_range_of_continuous_injective hφ_cont hφ_inj, Set.range_nonempty φ⟩

/-! ### Section 4.2: Order-preserving functions are constant on a cone or measure-preserving -/

/-- The range of an order-preserving function `f : 2^ω → 2^ω` is countably directed for Turing
reducibility (`main.tex:1110`). -/
theorem IsOrderPreserving.isCountablyDirected_range {f : (ℕ → Bool) → (ℕ → Bool)}
    (hop : IsOrderPreserving f) : IsCountablyDirected (Set.range f) := by
  classical
  intro B hBsub hBcnt
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨f zeroReal, Set.mem_range_self zeroReal, fun _ h ↦ h.elim⟩
  · obtain ⟨g, rfl⟩ := hBcnt.exists_eq_range hBne
    choose y hy using fun n ↦ hBsub (Set.mem_range_self n)
    refine ⟨f (uniformJoin y), Set.mem_range_self _, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← hy n]
    exact hop (turingLe_uniformJoin y n)

/-- An order-preserving function with cofinal range is measure-preserving (`main.tex:1112`). -/
theorem isMeasurePreserving_of_isOrderPreserving_isCofinal_range {f : (ℕ → Bool) → (ℕ → Bool)}
    (hop : IsOrderPreserving f) (hcof : IsCofinal (Set.range f)) : IsMeasurePreserving f := by
  intro a
  obtain ⟨_, ⟨b, rfl⟩, hab⟩ := hcof a
  exact ⟨b, fun x hbx ↦ turingLe_trans hab (hop hbx)⟩

/-- If `f : 2^ω → 2^ω` is Turing-invariant, has countable range, and every fiber's Martin game is
determined, then `f` is constant on a cone (`main.tex:1106`). -/
theorem isConstOnCone_of_countable_range {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) (hcnt : (Set.range f).Countable)
    (hdet : ∀ y ∈ Set.range f, IsDetermined (martinPointedPayoff (f ⁻¹' {y}))) :
    IsConstOnCone f := by
  classical
  have hcof_fib : ∃ y ∈ Set.range f, IsCofinal (f ⁻¹' {y}) := by
    by_contra hnone
    push Not at hnone
    obtain ⟨e, he⟩ := hcnt.exists_eq_range (Set.range_nonempty f)
    have hnot_cof : ∀ n : ℕ, ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, f x = e n → ¬ turingLe a x := by
      intro n
      have h := hnone (e n) (he ▸ Set.mem_range_self n)
      rw [isCofinal_def] at h
      push Not at h
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using h
    choose a ha using hnot_cof
    let u : ℕ → Bool := uniformJoin a
    have hfu : f u ∈ Set.range e := he ▸ Set.mem_range_self u
    obtain ⟨n, hn⟩ := hfu
    exact ha n u hn.symm (turingLe_uniformJoin a n)
  obtain ⟨y, hy, hcof⟩ := hcof_fib
  obtain ⟨T, hT, hTsub⟩ := martin_pointed_perfect_tree hcof (hdet y hy)
  refine ⟨y, treeToCantor T, fun x hx ↦ ?_⟩
  obtain ⟨z, hzT, hxz⟩ := hT.exists_mem_body_turingEquiv hx
  have hfz : f z = y := hTsub hzT
  rw [← hfz]
  exact hinv hxz

/-- **Theorem 4.6** (`thm:op_mp`, `main.tex:1095–1113`): an order-preserving function
`f : 2^ω → 2^ω` whose range satisfies the perfect-set dichotomy and whose point fibers have
determined Martin games is either constant on a cone or measure-preserving. -/
theorem orderPreserving_const_or_measurePreserving {f : (ℕ → Bool) → (ℕ → Bool)}
    (hop : IsOrderPreserving f)
    (hpst : (Set.range f).Countable ∨ ∃ P ⊆ Set.range f, Perfect P ∧ P.Nonempty)
    (hdet : ∀ y ∈ Set.range f, IsDetermined (martinPointedPayoff (f ⁻¹' {y}))) :
    IsConstOnCone f ∨ IsMeasurePreserving f := by
  rcases hpst with hcnt | ⟨P, hPsub, hP, hPne⟩
  · exact Or.inl (isConstOnCone_of_countable_range hop.isTuringInvariant hcnt hdet)
  · exact Or.inr <| isMeasurePreserving_of_isOrderPreserving_isCofinal_range hop <|
      isCofinal_of_isCountablyDirected_of_perfect_subset hop.isCountablyDirected_range
        hPsub hP hPne

/-- **Theorem 4.6 / Remark 4.7** (`rmk:op_mp_borel`, `main.tex:1115–1118`): every Borel
order-preserving function `f : 2^ω → 2^ω` is either constant on a cone or measure-preserving
(unconditional under standard Lean axioms). -/
theorem orderPreserving_const_or_measurePreserving_borel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hop : IsOrderPreserving f) :
    IsConstOnCone f ∨ IsMeasurePreserving f :=
  orderPreserving_const_or_measurePreserving hop
    (countable_or_exists_perfect_subset_of_analyticSet (analyticSet_range_of_measurable hf))
    fun y _ ↦ borel_determinacy (measurableSet_martinPointedPayoff (hf (measurableSet_singleton y)))

/-- **Projective Theorem 4.6** (`thm:op_mp` under `Descriptive.ProjectiveDeterminacy`): every
projective order-preserving function `f : 2^ω → 2^ω` is either constant on a cone or
measure-preserving. -/
theorem orderPreserving_const_or_measurePreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hop : IsOrderPreserving f) :
    IsConstOnCone f ∨ IsMeasurePreserving f :=
  orderPreserving_const_or_measurePreserving hop
    (countable_or_exists_perfect_subset_of_isProjectiveSet hPD
      (isProjectiveSet_range_of_isProjectiveFun hf))
    fun y _ ↦ hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff
        (isProjectiveSet_preimage_singleton_of_isProjectiveFun hf y))

/-! ### Section 4.4: Locally countable Borel quasi-orders (`main.tex:1289–1340`) -/

/-- A binary relation `r` on a measurable space `X` is a **Borel quasi-order** (`main.tex:1298`)
if it is reflexive, transitive, and has measurable graph in `X × X`. -/
def IsBorelQuasiOrder {X : Type*} [MeasurableSpace X] (r : X → X → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ MeasurableSet {p : X × X | r p.1 p.2}

/-- Definitional unfolding of `IsBorelQuasiOrder`. -/
theorem isBorelQuasiOrder_def {X : Type*} [MeasurableSpace X] (r : X → X → Prop) :
    IsBorelQuasiOrder r =
      ((∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
        MeasurableSet {p : X × X | r p.1 p.2}) := rfl

/-- A binary relation `r` on `X` is **locally countable** (`main.tex:1298`) if every element has
only countably many predecessors `{y | r y x}`. -/
def IsLocallyCountableQuasiOrder {X : Type*} (r : X → X → Prop) : Prop :=
  ∀ x : X, {y : X | r y x}.Countable

/-- Definitional unfolding of `IsLocallyCountableQuasiOrder`. -/
theorem isLocallyCountableQuasiOrder_def {X : Type*} (r : X → X → Prop) :
    IsLocallyCountableQuasiOrder r = ∀ x : X, {y : X | r y x}.Countable := rfl

/-- A quasi-order `rX` on `X` is **Borel reducible** to `rY` on `Y` (`main.tex:1304–1307`,
correcting the right-hand subscript typo `≤_X` to `≤_Y`) if some measurable `f : X → Y` satisfies
`rX x₁ x₂ ↔ rY (f x₁) (f x₂)` for all `x₁, x₂ : X`. -/
def QuasiOrderBorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (rX : X → X → Prop) (rY : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, rX x₁ x₂ ↔ rY (f x₁) (f x₂)

/-- Definitional unfolding of `QuasiOrderBorelReducible`. -/
theorem quasiOrderBorelReducible_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (rX : X → X → Prop) (rY : Y → Y → Prop) :
    QuasiOrderBorelReducible rX rY =
      ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, rX x₁ x₂ ↔ rY (f x₁) (f x₂) := rfl

/-- Borel reducibility of quasi-orders is reflexive. -/
theorem QuasiOrderBorelReducible.refl {X : Type*} [MeasurableSpace X] (r : X → X → Prop) :
    QuasiOrderBorelReducible r r :=
  ⟨id, measurable_id, fun _ _ ↦ Iff.rfl⟩

/-- Borel reducibility of quasi-orders is transitive. -/
theorem QuasiOrderBorelReducible.trans {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {rX : X → X → Prop} {rY : Y → Y → Prop} {rZ : Z → Z → Prop}
    (hXY : QuasiOrderBorelReducible rX rY) (hYZ : QuasiOrderBorelReducible rY rZ) :
    QuasiOrderBorelReducible rX rZ := by
  obtain ⟨f, hf, hf_red⟩ := hXY
  obtain ⟨g, hg, hg_red⟩ := hYZ
  exact ⟨g ∘ f, hg.comp hf, fun x₁ x₂ ↦ (hf_red x₁ x₂).trans (hg_red (f x₁) (f x₂))⟩

/-- A locally countable Borel quasi-order `rY` on `Y` is **universal** (`main.tex:1311`) if every
locally countable Borel quasi-order on a Polish space `X` (with its Borel $\sigma$-algebra) is
Borel reducible to `rY`. -/
def IsUniversalLocallyCountableBorelQuasiOrder {Y : Type*} [MeasurableSpace Y]
    (rY : Y → Y → Prop) : Prop :=
  IsBorelQuasiOrder rY ∧ IsLocallyCountableQuasiOrder rY ∧
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (rX : X → X → Prop),
      IsBorelQuasiOrder rX → IsLocallyCountableQuasiOrder rX → QuasiOrderBorelReducible rX rY

/-- Definitional unfolding of `IsUniversalLocallyCountableBorelQuasiOrder`. -/
theorem isUniversalLocallyCountableBorelQuasiOrder_def {Y : Type*} [MeasurableSpace Y]
    (rY : Y → Y → Prop) :
    IsUniversalLocallyCountableBorelQuasiOrder rY =
      (IsBorelQuasiOrder rY ∧ IsLocallyCountableQuasiOrder rY ∧
        ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
          (rX : X → X → Prop),
          IsBorelQuasiOrder rX → IsLocallyCountableQuasiOrder rX →
            QuasiOrderBorelReducible rX rY) := rfl

/-- The quasi-order $\le_T^*$ on Cantor space (`main.tex:1318–1325`): identical to Turing
reducibility on `2^ω \ {0}`, with `zeroReal` incomparable to every other element. -/
def turingLeStar (x y : ℕ → Bool) : Prop :=
  (turingLe x y ∧ x ≠ zeroReal ∧ y ≠ zeroReal) ∨ (x = zeroReal ∧ y = zeroReal)

/-- Definitional unfolding of `turingLeStar`. -/
theorem turingLeStar_def (x y : ℕ → Bool) :
    turingLeStar x y =
      ((turingLe x y ∧ x ≠ zeroReal ∧ y ≠ zeroReal) ∨ (x = zeroReal ∧ y = zeroReal)) := rfl

/-- Turing reducibility `turingLe` is a Borel quasi-order on Cantor space (`main.tex:1301`). -/
theorem isBorelQuasiOrder_turingLe : IsBorelQuasiOrder turingLe :=
  ⟨turingLe_refl, fun _ _ _ hxy hyz ↦ turingLe_trans hxy hyz, measurableSet_turingLe_prod⟩

/-- Turing reducibility `turingLe` is locally countable (`main.tex:1301`). -/
theorem isLocallyCountableQuasiOrder_turingLe : IsLocallyCountableQuasiOrder turingLe :=
  countable_turingPreds

/-- The modified Turing reducibility `turingLeStar` is a Borel quasi-order (`main.tex:1326`). -/
theorem isBorelQuasiOrder_turingLeStar : IsBorelQuasiOrder turingLeStar := by
  refine ⟨fun x ↦ ?_, fun x y z hxy hyz ↦ ?_, ?_⟩
  · by_cases hx : x = zeroReal
    · exact Or.inr ⟨hx, hx⟩
    · exact Or.inl ⟨turingLe_refl x, hx, hx⟩
  · rcases hxy with ⟨hxy, hx, hy⟩ | ⟨rfl, rfl⟩
    · rcases hyz with ⟨hyz, -, hz⟩ | ⟨hy0, rfl⟩
      · exact Or.inl ⟨turingLe_trans hxy hyz, hx, hz⟩
      · exact (hy hy0).elim
    · rcases hyz with ⟨-, hy0, -⟩ | ⟨-, rfl⟩
      · exact (hy0 rfl).elim
      · exact Or.inr ⟨rfl, rfl⟩
  · have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | turingLeStar p.1 p.2} =
        ({p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} ∩
          (Prod.fst ⁻¹' {zeroReal}ᶜ ∩ Prod.snd ⁻¹' {zeroReal}ᶜ)) ∪
        {(zeroReal, zeroReal)} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq, turingLeStar_def]
    rw [hEq]
    exact (measurableSet_turingLe_prod.inter
      (((measurableSet_singleton zeroReal).compl.preimage measurable_fst).inter
        ((measurableSet_singleton zeroReal).compl.preimage measurable_snd))).union
      (measurableSet_singleton (zeroReal, zeroReal))

/-- The modified Turing reducibility `turingLeStar` is locally countable (`main.tex:1326`). -/
theorem isLocallyCountableQuasiOrder_turingLeStar : IsLocallyCountableQuasiOrder turingLeStar := by
  intro x
  refine (countable_turingPreds x).mono ?_
  rintro y (⟨hyx, -, -⟩ | ⟨rfl, rfl⟩)
  · exact hyx
  · exact turingLe_refl zeroReal

/-- Turing reducibility `turingLe` is Borel reducible to `turingLeStar` via `x ↦ 1 ⊕ x`, showing
(together with `not_quasiOrderBorelReducible_turingLeStar_turingLe`) that `turingLeStar` lies
strictly above `turingLe` in Borel reducibility. -/
theorem quasiOrderBorelReducible_turingLe_turingLeStar :
    QuasiOrderBorelReducible turingLe turingLeStar := by
  let oneReal : ℕ → Bool := fun _ ↦ true
  let g : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ turingJoin oneReal x
  have hone_le_zero : turingLe oneReal zeroReal :=
    turingLe_iff_computableIn.mpr (Primrec.const true).to_comp.computableIn
  have hg_meas : Measurable g :=
    (continuous_turingJoin.comp
      ((continuous_const (y := oneReal)).prodMk continuous_id)).measurable
  have hg_ne : ∀ x : ℕ → Bool, g x ≠ zeroReal := fun x h ↦ by
    have h0 := congrFun h 0
    simp [g, oneReal, turingJoin_def, zeroReal_def] at h0
  have hg_equiv : ∀ x : ℕ → Bool, turingEquiv (g x) x := fun x ↦
    turingEquiv_iff.mpr
      ⟨turingJoin_turingLe_iff.mpr
        ⟨turingLe_trans hone_le_zero (zeroReal_turingLe x), turingLe_refl x⟩,
       turingLe_turingJoin_right oneReal x⟩
  refine ⟨g, hg_meas, fun x₁ x₂ ↦ ?_⟩
  rw [turingLeStar_def]
  have heq : turingLe x₁ x₂ ↔ turingLe (g x₁) (g x₂) :=
    ⟨fun h ↦ turingLe_trans (turingEquiv_iff.mp (hg_equiv x₁)).1
      (turingLe_trans h (turingEquiv_iff.mp (hg_equiv x₂)).2),
     fun h ↦ turingLe_trans (turingEquiv_iff.mp (hg_equiv x₁)).2
      (turingLe_trans h (turingEquiv_iff.mp (hg_equiv x₂)).1)⟩
  exact ⟨fun h ↦ Or.inl ⟨heq.mp h, hg_ne x₁, hg_ne x₂⟩, fun h ↦ by
    rcases h with ⟨hg12, -, -⟩ | ⟨h0, -⟩
    · exact heq.mpr hg12
    · exact (hg_ne x₁ h0).elim⟩

/-- **Theorem 4.15** (`main.tex:1328–1336`): the locally countable Borel quasi-order $\le_T^*$ is
not Borel reducible to Turing reducibility $\le_T$ (unconditional under standard Lean axioms). -/
theorem not_quasiOrderBorelReducible_turingLeStar_turingLe :
    ¬ QuasiOrderBorelReducible turingLeStar turingLe := by
  classical
  rintro ⟨f, hf_meas, hf_red⟩
  let oneReal : ℕ → Bool := fun _ ↦ true
  have hone_ne : oneReal ≠ zeroReal := fun h ↦ by
    have h0 := congrFun h 0
    simp [oneReal, zeroReal_def] at h0
  have hone_le_zero : turingLe oneReal zeroReal :=
    turingLe_iff_computableIn.mpr (Primrec.const true).to_comp.computableIn
  -- Extend `f` from `2^ω \ {0}` to all of `2^ω` by sending `zeroReal` to `f oneReal`, matching
  -- the computable degree `0` on `2^ω \ {0}`.
  let fStar : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ if x = zeroReal then f oneReal else f x
  have hfStar_meas : Measurable fStar :=
    Measurable.ite (measurableSet_singleton zeroReal) measurable_const hf_meas
  have hfStar_red : ∀ x y : ℕ → Bool, turingLe x y ↔ turingLe (fStar x) (fStar y) := by
    intro x y
    by_cases hx : x = zeroReal <;> by_cases hy : y = zeroReal
    · subst hx; subst hy
      simp [fStar, turingLe_refl]
    · subst hx
      simp only [fStar, ↓reduceIte, hy]
      rw [← hf_red oneReal y, turingLeStar_def]
      exact ⟨fun _ ↦ Or.inl ⟨turingLe_trans hone_le_zero (zeroReal_turingLe y), hone_ne, hy⟩,
        fun _ ↦ zeroReal_turingLe y⟩
    · subst hy
      simp only [fStar, ↓reduceIte, hx]
      rw [← hf_red x oneReal, turingLeStar_def]
      constructor
      · intro hx0
        exact Or.inl ⟨turingLe_trans hx0 (zeroReal_turingLe oneReal), hx, hone_ne⟩
      · rintro (⟨hx1, -, -⟩ | ⟨hx0, -⟩)
        · exact turingLe_trans hx1 hone_le_zero
        · exact (hx hx0).elim
    · simp only [fStar, hx, hy, ↓reduceIte]
      rw [← hf_red x y, turingLeStar_def]
      exact ⟨fun hxy ↦ Or.inl ⟨hxy, hx, hy⟩, fun h ↦ by
        rcases h with ⟨hxy, -, -⟩ | ⟨hx0, -⟩
        · exact hxy
        · exact (hx hx0).elim⟩
  have hfStar_op : IsOrderPreserving fStar := fun _ _ h ↦ (hfStar_red _ _).mp h
  have hfStar_not_const : ¬ IsConstOnCone fStar := by
    rintro ⟨c, a, ha⟩
    have ha_eq : turingEquiv (fStar a) c := ha a (turingLe_refl a)
    have hj_eq : turingEquiv (fStar (turingJump a)) c := ha (turingJump a) (turingLe_turingJump a)
    have hfeq : turingEquiv (fStar a) (fStar (turingJump a)) :=
      turingEquiv_trans ha_eq (turingEquiv_symm hj_eq)
    have hdeg_eq : turingEquiv a (turingJump a) :=
      turingEquiv_iff.mpr ⟨(hfStar_red _ _).mpr (turingEquiv_iff.mp hfeq).1,
        (hfStar_red _ _).mpr (turingEquiv_iff.mp hfeq).2⟩
    exact (degT_lt_degT_turingJump a).ne hdeg_eq
  have hfStar_mp : IsMeasurePreserving fStar :=
    (orderPreserving_const_or_measurePreserving_borel hfStar_meas hfStar_op).resolve_left
      hfStar_not_const
  obtain ⟨b, hb⟩ := hfStar_mp (f zeroReal)
  let x : ℕ → Bool := turingJoin b (turingJump zeroReal)
  have hx_ne : x ≠ zeroReal := fun hx0 ↦ by
    have h1 : turingLe (turingJump zeroReal) x := turingLe_turingJoin_right b (turingJump zeroReal)
    rw [hx0] at h1
    exact (degT_lt_degT_turingJump zeroReal).not_ge h1
  have hfx : turingLe (f zeroReal) (f x) := by
    have h := hb x (turingLe_turingJoin_left b (turingJump zeroReal))
    simpa [fStar, hx_ne] using h
  have hstar : turingLeStar zeroReal x := (hf_red zeroReal x).mpr hfx
  rw [turingLeStar_def] at hstar
  rcases hstar with ⟨-, h0, -⟩ | ⟨-, hx0⟩
  · exact h0 rfl
  · exact hx_ne hx0

/-- **Corollary 4.16** (`main.tex:1338–1340`): Turing reducibility $\le_T$ is not a universal
locally countable Borel quasi-order (unconditional under standard Lean axioms). -/
theorem not_isUniversalLocallyCountableBorelQuasiOrder_turingLe :
    ¬ IsUniversalLocallyCountableBorelQuasiOrder turingLe := fun huniv ↦
  not_quasiOrderBorelReducible_turingLeStar_turingLe <|
    huniv.2.2 (ℕ → Bool) turingLeStar isBorelQuasiOrder_turingLeStar
      isLocallyCountableQuasiOrder_turingLeStar

end Papers.arxiv_2305_19646
