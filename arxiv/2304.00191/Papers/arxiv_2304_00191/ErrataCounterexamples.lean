module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Partial groupoid representations and a relation with the Birget-Rhodes
   expansion", arXiv:2304.00191, https://arxiv.org/abs/2304.00191. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00191.BirgetRhodesTheorem

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies in `arXiv:2304.00191`

This module constructs compiling genuine-carrier counterexamples demonstrating two mathematical
issues in `arXiv:2304.00191` and confirming the necessity of the repairs in
`Papers/arxiv-2304.00191`:

1. **Omitted partition-of-unity relation $\sum_{e \in \mathcal{G}_0} [e] = 1$ in Definition 2.4
   (`main.tex:154-165`), Theorem 2.6 (`main.tex:175-177`), and Corollary 3.3 (`main.tex:390`)**:
   On the genuine one-object pair groupoid `𝒢 = PartialGroupoid.pair I` (`[Unique I]`) over any
   integral domain `K`, the zero map `π₀(g) = 0` satisfies all four relations (i)–(iv) of
   Definition 2.4 (`[g⁻¹][g][h] = [g⁻¹][gh]`, `[g][h][h⁻¹] = [gh][h⁻¹]`,
   `[r(g)][g] = [g] = [g][d(g)]`, and `[g][h] = 0` for `(g, h) ∉ 𝒢₂`), hence induces a unital
   `K`-algebra homomorphism on the unnormalized quotient sending `[g] ↦ 0` and `1 ↦ 1`. However,
   `π₀` is not a partial groupoid representation (`∑ e ∈ 𝒢₀, π₀(e) = 0 ≠ 1`), refuting
   Theorem 2.6's converse and showing the unnormalized quotient has rank `≥ 2` whereas `K𝒢^{BR}`
   has rank `1` (refuting Corollary 3.3 without `∑ e ∈ 𝒢₀, [e] = 1`).
2. **Range/domain index typo in the uniqueness proof of Theorem 3.2 (`main.tex:367, 372`)**:
   On `𝒢 = PartialGroupoid.pair Bool`, for `h = (false, true)` and `b = (false, true)` we have
   `b⁻¹ = (true, false) ∈ Y_h` (`d(b) = r(b⁻¹) = d(h)`), whereas
   `r(b) = (false, false) ≠ (true, true) = d(h)`.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v

section UnnormalizedQuotientCounterexample

/-- The unnormalized relations on `FreeAlgebra K G` given by the four relations
`[g⁻¹][g][h] = [g⁻¹][gh]`, `[g][h][h⁻¹] = [gh][h⁻¹]`, `[r(g)][g] = [g] = [g][d(g)]`, and
`[g][h] = 0` (`(g, h) ∉ 𝒢₂`), omitting the partition-of-unity relation `∑ e ∈ 𝒢₀, [e] = 1`. -/
inductive UnnormalizedPartialGroupoidRel (K : Type v) [CommRing K]
    {G : Type u} (𝒢 : PartialGroupoid G) :
    FreeAlgebra K G → FreeAlgebra K G → Prop
  | inv_mul_comp ⦃g h : G⦄ (hgh : 𝒢.Comp g h) :
      UnnormalizedPartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K (𝒢.inv g) * FreeAlgebra.ι K g * FreeAlgebra.ι K h)
        (FreeAlgebra.ι K (𝒢.inv g) * FreeAlgebra.ι K (𝒢.mul g h hgh))
  | mul_comp_inv ⦃g h : G⦄ (hgh : 𝒢.Comp g h) :
      UnnormalizedPartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K h * FreeAlgebra.ι K (𝒢.inv h))
        (FreeAlgebra.ι K (𝒢.mul g h hgh) * FreeAlgebra.ι K (𝒢.inv h))
  | ran_mul (g : G) :
      UnnormalizedPartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K (𝒢.ran g) * FreeAlgebra.ι K g)
        (FreeAlgebra.ι K g)
  | mul_dom (g : G) :
      UnnormalizedPartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K (𝒢.dom g))
        (FreeAlgebra.ι K g)
  | mul_not_comp ⦃g h : G⦄ (hgh : ¬ 𝒢.Comp g h) :
      UnnormalizedPartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K h) 0

/-- The unnormalized quotient algebra defined literally by the four binary/absorption relations
on `FreeAlgebra K G` without `∑ e ∈ 𝒢₀, [e] = 1`. -/
abbrev UnnormalizedPartialGroupoidAlgebra (K : Type v) [CommRing K]
    {G : Type u} (𝒢 : PartialGroupoid G) :=
  RingQuot (UnnormalizedPartialGroupoidRel K 𝒢)

/-- Counterexample on `PartialGroupoid.pair I` (`[Unique I]`, e.g. `I = Unit`) over any integral
domain `K`: there exists a unital `K`-algebra homomorphism
`φ₀ : UnnormalizedPartialGroupoidAlgebra K (PartialGroupoid.pair I) →ₐ[K] K` whose restriction
`g ↦ φ₀ [g]` is NOT a partial groupoid representation (`∑ e ∈ 𝒢₀, φ₀ [e] = 0 ≠ 1`), and
`UnnormalizedPartialGroupoidAlgebra K (PartialGroupoid.pair I)` is not isomorphic as a unital
`K`-algebra to `GroupoidAlgebra K (birgetRhodes (PartialGroupoid.pair I))`. -/
theorem unnormalized_quotient_counterexample (K : Type v) [CommRing K] [IsDomain K]
    (I : Type u) [Unique I]
    [Fintype (PartialGroupoid.pair I).identities]
    [Fintype (PartialGroupoid.pair I).birgetRhodes.identities] :
    let 𝒢 := PartialGroupoid.pair I
    ∃ φ₀ : UnnormalizedPartialGroupoidAlgebra K 𝒢 →ₐ[K] K,
      (∀ g : I × I,
        φ₀ (RingQuot.mkAlgHom K (UnnormalizedPartialGroupoidRel K 𝒢) (FreeAlgebra.ι K g)) = 0) ∧
      (¬ IsPartialRep 𝒢 (fun g ↦
        φ₀ (RingQuot.mkAlgHom K (UnnormalizedPartialGroupoidRel K 𝒢) (FreeAlgebra.ι K g)))) ∧
      IsEmpty (UnnormalizedPartialGroupoidAlgebra K 𝒢 ≃ₐ[K]
        GroupoidAlgebra K (birgetRhodes 𝒢)) := by
  intro 𝒢
  let pt : I × I := (default, default)
  let f₀ : FreeAlgebra K (I × I) →ₐ[K] K :=
    FreeAlgebra.lift K (fun _ ↦ (0 : K))
  have hrel : ∀ {a b : FreeAlgebra K (I × I)},
      UnnormalizedPartialGroupoidRel K 𝒢 a b → f₀ a = f₀ b := by
    intro a b hab
    cases hab with
    | inv_mul_comp _ => simp [f₀]
    | mul_comp_inv _ => simp [f₀]
    | ran_mul _ => simp [f₀]
    | mul_dom _ => simp [f₀]
    | mul_not_comp _ => simp [f₀]
  let φ₀ : UnnormalizedPartialGroupoidAlgebra K 𝒢 →ₐ[K] K :=
    RingQuot.liftAlgHom K ⟨f₀, fun _ _ h ↦ hrel h⟩
  have hφ₀_gen : ∀ g : I × I,
      φ₀ (RingQuot.mkAlgHom K (UnnormalizedPartialGroupoidRel K 𝒢) (FreeAlgebra.ι K g)) = 0 := by
    intro g
    dsimp [φ₀]
    simp [f₀]
  refine ⟨φ₀, hφ₀_gen, ?_, ?_⟩
  · intro hrep
    have hsum := hrep.sum_identities
    simp only [hφ₀_gen, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  · refine ⟨fun e ↦ ?_⟩
    have hbr_one :
        (1 : GroupoidAlgebra K (birgetRhodes 𝒢)) =
          GroupoidAlgebra.of (birgetRhodes 𝒢) K
            ⟨{pt}, pt,
              by intro x _; simp [𝒢, pt, mem_domFiber_iff, Subsingleton.elim _ (default : I)],
              by simp [𝒢, pt], by simp [𝒢, pt]⟩ := by
      rw [GroupoidAlgebra.one_def]
      have huniv :
          (Finset.univ : Finset (birgetRhodes 𝒢).identities) =
            {⟨⟨{pt}, pt,
                by intro x _; simp [𝒢, pt, mem_domFiber_iff, Subsingleton.elim _ (default : I)],
                by simp [𝒢, pt], by simp [𝒢, pt]⟩,
              birgetRhodes_isIdentity_iff.mpr (by simp [𝒢, pt])⟩} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Subtype.ext
        rcases z with ⟨⟨A, g, hA, hdom, hinv⟩, hz⟩
        have hg : g = pt := Subsingleton.elim g pt
        subst hg
        ext1
        · ext x
          have hx : x = pt := Subsingleton.elim x pt
          subst hx
          simp only [Finset.mem_singleton, iff_true]
          exact Subsingleton.elim (𝒢.dom pt) pt ▸ hdom
        · rfl
      rw [huniv, Finset.sum_singleton]
    have hgen_idem :
        let x := RingQuot.mkAlgHom K (UnnormalizedPartialGroupoidRel K 𝒢)
          (FreeAlgebra.ι K pt)
        x * x = x := by
      intro x
      have hran : 𝒢.ran pt = pt := Subsingleton.elim _ _
      have hrel1 := RingQuot.mkAlgHom_rel (S := K)
        (UnnormalizedPartialGroupoidRel.ran_mul (K := K) (𝒢 := 𝒢) pt)
      rw [hran] at hrel1
      simpa [x, map_mul] using hrel1
    let ψ : GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] K := φ₀.comp e.symm.toAlgHom
    have hψ_one : ψ 1 = 1 := map_one ψ
    let x := RingQuot.mkAlgHom K (UnnormalizedPartialGroupoidRel K 𝒢) (FreeAlgebra.ι K pt)
    have hφ₀_x : φ₀ x = 0 := hφ₀_gen pt
    let φ₁_free : FreeAlgebra K (I × I) →ₐ[K] K :=
      FreeAlgebra.lift K (fun _ ↦ (1 : K))
    have hrel₁ : ∀ {a b : FreeAlgebra K (I × I)},
        UnnormalizedPartialGroupoidRel K 𝒢 a b → φ₁_free a = φ₁_free b := by
      intro a b hab
      cases hab with
      | inv_mul_comp _ => simp [φ₁_free]
      | mul_comp_inv _ => simp [φ₁_free]
      | ran_mul _ => simp [φ₁_free]
      | mul_dom _ => simp [φ₁_free]
      | mul_not_comp hnc =>
        exfalso
        apply hnc
        simp only [𝒢, PartialGroupoid.pair_comp_iff]
        exact Subsingleton.elim _ _
    let φ₁ : UnnormalizedPartialGroupoidAlgebra K 𝒢 →ₐ[K] K :=
      RingQuot.liftAlgHom K ⟨φ₁_free, fun _ _ h ↦ hrel₁ h⟩
    have hφ₁_x : φ₁ x = 1 := by
      dsimp [x, φ₁]
      simp [φ₁_free]
    have hx_ne : x ≠ 0 ∧ x ≠ 1 := by
      refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩
      · rw [hx0, map_zero] at hφ₁_x
        exact zero_ne_one hφ₁_x
      · rw [hx1, map_one] at hφ₀_x
        exact one_ne_zero hφ₀_x
    have hex_idem : e x * e x = e x := by
      rw [← map_mul, hgen_idem]
    let y₀ : BirgetRhodesElem 𝒢 :=
      ⟨{pt}, pt,
        by intro a _; simp [𝒢, pt, mem_domFiber_iff, Subsingleton.elim _ (default : I)],
        by simp [𝒢, pt], by simp [𝒢, pt]⟩
    have hex_coeff : ∃ c : K, e x = c • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀ := by
      refine ⟨(e x).coeff y₀, ?_⟩
      apply GroupoidAlgebra.ext
      ext z
      have hzy : z = y₀ := by
        rcases z with ⟨A, g, hA, hdom, _⟩
        have hg : g = pt := Subsingleton.elim g pt
        subst hg
        ext1
        · ext a
          have ha : a = pt := Subsingleton.elim a pt
          subst ha
          simp only [y₀, Finset.mem_singleton, iff_true]
          exact Subsingleton.elim (𝒢.dom pt) pt ▸ hdom
        · rfl
      subst hzy
      simp [GroupoidAlgebra.of]
    obtain ⟨c, hc⟩ := hex_coeff
    have hc_idem : c * c = c := by
      have h1 : (c * c) • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀ =
          c • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀ := by
        calc (c * c) • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀
            = (c • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀) *
                (c • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀) := by
              rw [GroupoidAlgebra.smul_mul', GroupoidAlgebra.mul_smul', smul_smul,
                GroupoidAlgebra.of_isIdentity_mul_self
                  (birgetRhodes_isIdentity_iff.mpr
                    (by simp [𝒢, Subsingleton.elim _ (default : I)]))]
          _ = e x * e x := by rw [← hc]
          _ = e x := hex_idem
          _ = c • GroupoidAlgebra.of (birgetRhodes 𝒢) K y₀ := hc
      have hcoeff0 := congrArg (fun a : GroupoidAlgebra K (birgetRhodes 𝒢) ↦ a.coeff y₀) h1
      simp only [GroupoidAlgebra.coeff_smul, GroupoidAlgebra.coeff_of, Finsupp.smul_single,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff0
      exact hcoeff0
    have hc01 : c = 0 ∨ c = 1 := by
      have hfac : c * (c - 1) = 0 := by
        calc c * (c - 1) = c * c - c := mul_sub_one c c
          _ = 0 := sub_eq_zero.mpr hc_idem
      rcases mul_eq_zero.mp hfac with hc0 | hc1
      · exact Or.inl hc0
      · exact Or.inr (sub_eq_zero.mp hc1)
    rcases hc01 with rfl | rfl
    · rw [zero_smul] at hc
      exact hx_ne.1 (e.injective (hc.trans (map_zero e).symm))
    · rw [one_smul, ← hbr_one, ← map_one e] at hc
      exact hx_ne.2 (e.injective hc)

end UnnormalizedQuotientCounterexample

section Theorem32IndexErratum

/-- Genuine-carrier counterexample showing that `b⁻¹ ∈ Y_h` implies `d(b) = d(h)` rather than
`r(b) = d(h)`: in `PartialGroupoid.pair Bool`, `h = (false, true)` and `b = (false, true)` satisfy
`b⁻¹ = (true, false) ∈ Y_h` (`d(b) = r(b⁻¹) = d(h)`), whereas
`r(b) = (false, false) ≠ (true, true) = d(h)`. -/
theorem theorem32_uniqueness_range_typo_counterexample :
    let 𝒢 := PartialGroupoid.pair Bool
    let h : Bool × Bool := (false, true)
    let b : Bool × Bool := (false, true)
    𝒢.inv b ∈ domFiber 𝒢 h ∧ 𝒢.dom b = 𝒢.dom h ∧ 𝒢.ran b ≠ 𝒢.dom h := by
  simp [mem_domFiber_iff]

end Theorem32IndexErratum

end Papers.arxiv_2304_00191
