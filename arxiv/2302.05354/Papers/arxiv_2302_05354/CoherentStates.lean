module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.Restriction

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Pullback POVM on the Group and Coherent State Systems

This module formalizes Section 3, Subsections 3.3 (*Further analysis*, `sec: povm`) and 3.4
(*Coherent states*, `sec: coherent`) of *Quantum Reference Frames on Finite Homogeneous Spaces*
(`arXiv:2302.05354v1`) by Jan Głowacki, Leon Loveridge, and James Waldron, under standard Lean
axioms.

## Main declarations

* `isRegular_iff_stabilizer_eq_bot`: characterisation of a principal homogeneous space
  (`IsRegular G X`) via triviality of a base-point stabiliser $G_x = \bot$.
* `pullbackPOVM`, `isPOVM_pullbackPOVM`, `isCovariantPOVM_pullbackPOVM`: the rank-one covariant
  POVM $E : G \to B(L^2(X))$, $g \mapsto \frac{1}{|H|} P_{g \cdot x}$ obtained by pulling back
  and normalising the canonical PVM $P$ along the orbit map $g \mapsto g \cdot x$.
* `pullbackPOVM_tfae`: **Proposition 4** (6-way equivalence between $X$ being a principal
  homogeneous space `IsRegular G X`, $H = G_x$ being trivial, $E$ being a PVM, $E$
  having the norm-1 property, state localisability at every $g \in G$, and pure-state
  localisability at every $g \in G$).
* `finrank_l2Space_lt_card_of_stabilizer_ne_bot`, `not_isPVM_of_finrank_lt_card`,
  `not_isCovariantPOVM_isPVM_of_finrank_lt_card`: **Remark 4** (dimension obstruction
  $|G| > \dim L^2(X)$ ruling out covariant PVMs on $G$ when $H$ is nontrivial).
* `stabilizerTwirl`, `yenPullback`, `yenPullback_eq_yen_comp_stabilizerTwirl`,
  `restrictionMap_canonicalProj_yenPullbackOp`: **Proposition 5 (`prop: yen_E_factor`)** and its
  restriction corollary, factoring $\yen^E = \yen_x \circ \mathrm{av}_H$ through the $H$-twirl.
* `coherentVec`, `IsCompleteCoherentStates`, `IsIdealCoherentStates`, `coherentStates_tfae`,
  `sum_pureProj_coherentVec`, `pullbackPOVM_eq_smul_pureProj_coherentVec`:
  the coherent state system $\tilde{E}(g) = \delta_{gH} = |gH\rangle$, **Proposition 6
  (`prop: povm_coherent`)** (5-way equivalence between principality, trivial stabiliser,
  sharpness of $E$, completeness, and ideality), and the scaled resolution of the identity
  $\sum_{g \in G} |gH\rangle\langle gH| = |H|\,\mathbb{I}$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`):
  - Section 3.3 (`\label{sec: povm}`): `pullbackPOVM` through
    `restrictionMap_canonicalProj_yenPullbackOp`, including Proposition 4 (`pullbackPOVM_tfae`),
    Remark 4 (`not_isCovariantPOVM_isPVM_of_finrank_lt_card`), and Proposition 5
    (`\label{prop: yen_E_factor}`, `yenPullback_eq_yen_comp_stabilizerTwirl`).
  - Section 3.4 (`\label{sec: coherent}`): `coherentVec` through
    `pullbackPOVM_eq_smul_ketBra_coherentVec`, including Proposition 6
    (`\label{prop: povm_coherent}`, `coherentStates_tfae`) and the resolution of the identity
    (`sum_pureProj_coherentVec`).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2302_05354

/-! ### Principal Homogeneous Spaces and the Pullback POVM `E` on `G` -/

section PullbackPOVM

/-- A `G`-action on `X` is regular (i.e. `X` is a principal homogeneous `G`-space) if `X` is
nonempty, `G` acts pretransitively on `X`, and every point stabiliser is trivial. -/
def IsRegular (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ MulAction.IsPretransitive G X ∧ ∀ y : X, MulAction.stabilizer G y = ⊥

/-- For a pretransitive `G`-action on `X` with base point `x ∈ X`, `X` is a principal homogeneous
space (`IsRegular G X`) if and only if the stabiliser of `x` is trivial. -/
theorem isRegular_iff_stabilizer_eq_bot {G X : Type*} [Group G] [MulAction G X]
    [hpre : MulAction.IsPretransitive G X] (x : X) :
    IsRegular G X ↔ MulAction.stabilizer G x = ⊥ := by
  unfold IsRegular
  refine ⟨fun h => h.2.2 x, fun hx => ⟨⟨x⟩, hpre, fun y => ?_⟩⟩
  obtain ⟨s, rfl⟩ := MulAction.exists_smul_eq G x y
  ext k
  simp only [Subgroup.mem_bot]
  refine ⟨fun hk => ?_, fun hk => hk ▸ (MulAction.stabilizer G (s • x)).one_mem⟩
  have hconj : s⁻¹ * k * s ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp hk,
      inv_smul_smul]
  have h1 : s⁻¹ * k * s = 1 := by
    rw [hx, Subgroup.mem_bot] at hconj
    exact hconj
  calc
    k = s * (s⁻¹ * k * s) * s⁻¹ := by simp [mul_assoc]
    _ = s * 1 * s⁻¹ := by rw [h1]
    _ = 1 := by simp

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- Orbit map `π : G → X`, `g ↦ g • x`, corresponding to `G → G / G_x` under `cosetEquiv G x`. -/
def orbitMap (x : X) (g : G) : X := g • x

theorem orbitMap_eq_cosetEquiv [MulAction.IsPretransitive G X] (x : X) (g : G) :
    orbitMap G x g = cosetEquiv G x (QuotientGroup.mk g) := rfl

section FinitePullback

variable [MulAction.IsPretransitive G X] [Fintype G] [Fintype X] [DecidableEq X]

/-- The rank-one covariant pullback POVM `E : G → B(L²(X))`, `g ↦ (1 / |G_x|) P_{g • x}`. -/
noncomputable def pullbackPOVM (x : X) (g : G) : l2Space X →L[ℂ] l2Space X :=
  ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) • canonicalProj (g • x)

omit [MulAction.IsPretransitive G X] in
theorem pullbackPOVM_def (x : X) (g : G) :
    pullbackPOVM G x g =
      ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) • canonicalProj (g • x) := by
  unfold pullbackPOVM; rfl

omit [MulAction.IsPretransitive G X] in
theorem pullbackPOVM_nonneg (x : X) (g : G) : 0 ≤ pullbackPOVM G x g := by
  rw [pullbackPOVM_def]
  have hnonneg : (0 : ℂ) ≤ ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) := by
    exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg _)
  exact smul_nonneg hnonneg (pureProj_nonneg (basisVec (g • x)))

/-- Sum of `P_{g • x}` over `g ∈ G` equals `|G_x| • 𝕀`. -/
theorem sum_canonicalProj_orbit (x : X) :
    (∑ g : G, canonicalProj (g • x)) =
      (Fintype.card (MulAction.stabilizer G x) : ℂ) • (1 : l2Space X →L[ℂ] l2Space X) := by
  let H := MulAction.stabilizer G x
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => p.1.out * p.2.1
      invFun := fun g =>
        ⟨QuotientGroup.mk g,
          ⟨(QuotientGroup.mk (s := H) g).out⁻¹ * g,
            QuotientGroup.leftRel_apply.mp
              (Quotient.exact (Quotient.out_eq' (QuotientGroup.mk (s := H) g)))⟩⟩
      left_inv := fun ⟨q, h⟩ => by
        have hq : QuotientGroup.mk (s := H) (q.out * h.1) = q := by
          conv_rhs => rw [← Quotient.out_eq' q]
          exact Quotient.sound (QuotientGroup.leftRel_apply.mpr (by simp [inv_mem h.2]))
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only
        rw [hq, inv_mul_cancel_left]
      right_inv := fun g => mul_inv_cancel_left _ g }
  have hsum : (∑ g : G, canonicalProj (g • x)) =
      ∑ q : G ⧸ H, ∑ h : H, canonicalProj ((q.out * h.1) • x) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hsum]
  have hinner : ∀ q : G ⧸ H,
      (∑ h : H, canonicalProj ((q.out * h.1) • x)) =
        (Fintype.card H : ℂ) • canonicalProj (q.out • x) := by
    intro q
    have hconst : ∀ h : H, canonicalProj ((q.out * h.1) • x) = canonicalProj (q.out • x) := by
      intro h
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.2]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [hinner, ← Finset.smul_sum]
  congr 1
  have horb : (∑ q : G ⧸ H, canonicalProj (q.out • x)) = ∑ y : X, canonicalProj y := by
    refine Fintype.sum_equiv (cosetEquiv G x) _ _ fun q => ?_
    have hq : cosetEquiv G x q = q.out • x := by
      conv_lhs => rw [← Quotient.out_eq' q]
      rfl
    rw [hq]
  rw [horb, sum_canonicalProj X]

/-- Normalisation `∑_{g ∈ G} E_g = 𝕀` of the pullback POVM `E`. -/
theorem sum_pullbackPOVM (x : X) :
    (∑ g : G, pullbackPOVM G x g) = 1 := by
  simp_rw [pullbackPOVM_def, ← Finset.smul_sum, sum_canonicalProj_orbit G x, smul_smul]
  have hne : (Fintype.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    have : Nonempty (MulAction.stabilizer G x) := ⟨⟨1, (MulAction.stabilizer G x).one_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]

/-- `pullbackPOVM G x` is a finite POVM on `L²(X)` indexed by `G`. -/
theorem isPOVM_pullbackPOVM (x : X) : IsPOVM (pullbackPOVM G x) :=
  ⟨pullbackPOVM_nonneg G x, sum_pullbackPOVM G x⟩

omit [MulAction.IsPretransitive G X] in
/-- Left `G`-covariance of `pullbackPOVM G x`: `U_R(k) E_g U_R(k)* = E_{k g}`. -/
theorem covariant_pullbackPOVM (x : X) (k g : G) :
    conjAction (frameRep (G := G) (X := X)) k (pullbackPOVM G x g) =
      pullbackPOVM G x (k * g) := by
  rw [pullbackPOVM_def, pullbackPOVM_def, map_smul, conjAction_apply_comp,
    covariant_canonicalProj k (g • x), mul_smul]

/-- `pullbackPOVM G x` is a `G`-covariant POVM with respect to `frameRep`. -/
theorem isCovariantPOVM_pullbackPOVM (x : X) :
    IsCovariantPOVM (frameRep (G := G) (X := X)) (pullbackPOVM G x) :=
  ⟨isPOVM_pullbackPOVM G x, covariant_pullbackPOVM G x⟩

omit [MulAction.IsPretransitive G X] in
theorem pullbackPOVM_ne_zero (x : X) (g : G) : pullbackPOVM G x g ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 (basisVec (g • x))
  rw [pullbackPOVM_def, smul_apply, canonicalProj_def, pureProj_apply_self, zero_apply] at heval
  have hne : (Fintype.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    have : Nonempty (MulAction.stabilizer G x) := ⟨⟨1, (MulAction.stabilizer G x).one_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hne)
  exact basisVec_ne_zero (g • x) ((smul_eq_zero.mp heval).resolve_left hc)

omit [MulAction.IsPretransitive G X] in
theorem norm_pullbackPOVM (x : X) (g : G) :
    ‖pullbackPOVM G x g‖ = (Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ := by
  rw [pullbackPOVM_def, norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hproj : ‖canonicalProj (g • x)‖ = 1 :=
    isPVM_canonicalProj.hasNormOneProperty (g • x) (fun h0 => by
      have heval := DFunLike.congr_fun h0 (basisVec (g • x))
      rw [canonicalProj_def, pureProj_apply_self, zero_apply] at heval
      exact basisVec_ne_zero (g • x) heval)
  rw [hproj, mul_one]

/-- A Born-rule probability distribution `p^E_ω` for a POVM `E` is localised at `g` (equal to `δ_g`)
if and only if `p^E_ω(g) = 1`. -/
theorem bornProb_eq_indicator_iff {K Y : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [Fintype Y] [DecidableEq Y]
    {E : Y → (K →L[ℂ] K)} {ω : K →L[ℂ] K} (hE : IsPOVM E) (hω : IsDensityOp ω) (g : Y) :
    (∀ k : Y, bornProb E ω k = if k = g then 1 else 0) ↔ bornProb E ω g = 1 := by
  refine ⟨fun h => by simpa using h g, fun hg k => ?_⟩
  by_cases hkg : k = g
  · subst hkg; simpa using hg
  · simp only [hkg, ↓reduceIte]
    have hsum : bornProb E ω g + ∑ j ∈ Finset.univ.erase g, bornProb E ω j = 1 := by
      rw [Finset.add_sum_erase Finset.univ (bornProb E ω) (Finset.mem_univ g), sum_bornProb hE hω]
    rw [hg] at hsum
    have herase : ∑ j ∈ Finset.univ.erase g, bornProb E ω j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => bornProb_nonneg hE hω j)).mp herase k
      (Finset.mem_erase.mpr ⟨hkg, Finset.mem_univ k⟩)

/-- For a finite transitive `G`-space `X` with base point
`x ∈ X` and pullback POVM `E_g = |G_x|⁻¹ P_{g • x}`, the following six conditions are equivalent:
1. `X` is a principal homogeneous space (`G_y = ⊥` for all `y ∈ X`);
2. `H = G_x` is trivial;
3. `E` is sharp (a projection-valued measure);
4. `E` satisfies the norm-1 property;
5. For every `g ∈ G`, there is a state `ω` on `B(L²(X))` localised at `g` (`p^E_ω = δ_g`);
6. For every `g ∈ G`, there is a pure state `P_φ` (`‖φ‖ = 1`) localised at `g` (`p^E_φ = δ_g`). -/
theorem pullbackPOVM_tfae [DecidableEq G] (x : X) :
    [IsRegular G X,
      MulAction.stabilizer G x = ⊥,
      IsPVM (pullbackPOVM G x),
      HasNormOneProperty (pullbackPOVM G x),
      ∀ g : G, ∃ ω : l2Space X →L[ℂ] l2Space X,
        IsDensityOp ω ∧ ∀ k : G, bornProb (pullbackPOVM G x) ω k = if k = g then 1 else 0,
      ∀ g : G, ∃ φ : l2Space X,
        ‖φ‖ = 1 ∧ ∀ k : G, bornProb (pullbackPOVM G x) (pureProj φ) k = if k = g then 1 else 0
    ].TFAE := by
  have h12 : IsRegular G X ↔ MulAction.stabilizer G x = ⊥ :=
    isRegular_iff_stabilizer_eq_bot x
  have hcard_one : MulAction.stabilizer G x = ⊥ ↔ Fintype.card (MulAction.stabilizer G x) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨fun hbot => ⟨⟨1, (MulAction.stabilizer G x).one_mem⟩, fun ⟨h, hh⟩ =>
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hh))⟩, ?_⟩
    rintro ⟨⟨u, hu⟩, huniq⟩
    ext k
    simp only [Subgroup.mem_bot]
    refine ⟨fun hk => ?_, fun hk => hk ▸ (MulAction.stabilizer G x).one_mem⟩
    have h1 := congr_arg Subtype.val (huniq ⟨1, (MulAction.stabilizer G x).one_mem⟩)
    have hh' := congr_arg Subtype.val (huniq ⟨k, hk⟩)
    exact hh'.trans h1.symm
  have h32 : IsPVM (pullbackPOVM G x) ↔ MulAction.stabilizer G x = ⊥ := by
    refine ⟨fun hpvm => ?_, fun hbot => ?_⟩
    · have hno1 := hpvm.hasNormOneProperty
      have hnorm := hno1 1 (pullbackPOVM_ne_zero G x 1)
      rw [norm_pullbackPOVM G x 1] at hnorm
      have hrc : (Fintype.card (MulAction.stabilizer G x) : ℝ) = 1 := by
        have := congr_arg Inv.inv hnorm
        simpa using this
      exact hcard_one.mpr (by exact_mod_cast hrc)
    · have hc1 := hcard_one.mp hbot
      refine ⟨fun g => ?_, sum_pullbackPOVM G x⟩
      rw [pullbackPOVM_def, hc1]
      simp only [Nat.cast_one, inv_one, Complex.ofReal_one, one_smul]
      exact isStarProjection_pureProj (basisVec (g • x))
  have h42 : HasNormOneProperty (pullbackPOVM G x) ↔ MulAction.stabilizer G x = ⊥ := by
    refine ⟨fun hno1 => ?_, fun hbot => (h32.mpr hbot).hasNormOneProperty⟩
    have hnorm := hno1 1 (pullbackPOVM_ne_zero G x 1)
    rw [norm_pullbackPOVM G x 1] at hnorm
    have hrc : (Fintype.card (MulAction.stabilizer G x) : ℝ) = 1 := by
      have := congr_arg Inv.inv hnorm
      simpa using this
    exact hcard_one.mpr (by exact_mod_cast hrc)
  have h54 : (∀ g : G, ∃ ω : l2Space X →L[ℂ] l2Space X,
      IsDensityOp ω ∧ ∀ k : G, bornProb (pullbackPOVM G x) ω k = if k = g then 1 else 0) ↔
      HasNormOneProperty (pullbackPOVM G x) := by
    have hprop1 := (normOneProperty_tfae (isPOVM_pullbackPOVM G x)).out 1 2
    refine ⟨fun h => hprop1.mpr fun g _ => ?_, fun h g => ?_⟩
    · obtain ⟨ω, hω, hprob⟩ := h g
      exact ⟨ω, hω, (bornProb_eq_indicator_iff (isPOVM_pullbackPOVM G x) hω g).mp hprob⟩
    · obtain ⟨ω, hω, hprob⟩ := hprop1.mp h g (pullbackPOVM_ne_zero G x g)
      exact ⟨ω, hω, (bornProb_eq_indicator_iff (isPOVM_pullbackPOVM G x) hω g).mpr hprob⟩
  have h64 : (∀ g : G, ∃ φ : l2Space X,
      ‖φ‖ = 1 ∧ ∀ k : G, bornProb (pullbackPOVM G x) (pureProj φ) k = if k = g then 1 else 0) ↔
      HasNormOneProperty (pullbackPOVM G x) := by
    have hprop1 := (normOneProperty_tfae (isPOVM_pullbackPOVM G x)).out 1 3
    refine ⟨fun h => hprop1.mpr fun g _ => ?_, fun h g => ?_⟩
    · obtain ⟨φ, hφ, hprob⟩ := h g
      exact ⟨φ, hφ,
        (bornProb_eq_indicator_iff (isPOVM_pullbackPOVM G x)
          (isPureDensityOp_pureProj hφ).isDensityOp g).mp hprob⟩
    · obtain ⟨φ, hφ, hprob⟩ := hprop1.mp h g (pullbackPOVM_ne_zero G x g)
      exact ⟨φ, hφ,
        (bornProb_eq_indicator_iff (isPOVM_pullbackPOVM G x)
          (isPureDensityOp_pureProj hφ).isDensityOp g).mpr hprob⟩
  refine List.tfae_of_forall (b := MulAction.stabilizer G x = ⊥) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h12
  · exact Iff.rfl
  · exact h32
  · exact h42
  · exact h54.trans h42
  · exact h64.trans h42

/-! ### Remark 4: Dimension Obstruction to Covariant PVMs on `G` -/

omit [DecidableEq X] in
/-- If `H = G_x` is nontrivial, then
`dim L²(X) = |X| < |G|`. -/
theorem finrank_l2Space_lt_card_of_stabilizer_ne_bot (x : X)
    (hne : MulAction.stabilizer G x ≠ ⊥) :
    Module.finrank ℂ (l2Space X) < Fintype.card G := by
  classical
  rw [finrank_l2Space, ← card_mul_stabilizer G x]
  have hx : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  have h1 : 1 < Fintype.card (MulAction.stabilizer G x) := by
    rw [Fintype.one_lt_card_iff]
    have hex : ∃ h ∈ MulAction.stabilizer G x, h ≠ 1 := by
      by_contra h
      push Not at h
      apply hne
      ext k
      simp only [Subgroup.mem_bot]
      exact ⟨h k, fun hk => hk ▸ (MulAction.stabilizer G x).one_mem⟩
    obtain ⟨h, hh, hh1⟩ := hex
    exact ⟨⟨h, hh⟩, ⟨1, (MulAction.stabilizer G x).one_mem⟩, fun heq =>
      hh1 (congr_arg Subtype.val heq)⟩
  exact lt_mul_of_one_lt_right hx h1

private lemma one_le_re_trace_of_isStarProjection {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {P : K →L[ℂ] K} (hP : IsStarProjection P) (hP0 : P ≠ 0) :
    1 ≤ (LinearMap.trace ℂ K P.toLinearMap).re := by
  have hex : ∃ w : K, P w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  set v : K := P w
  have hPv : P v = v := by
    have := DFunLike.congr_fun hP.isIdempotentElem w
    simpa [ContinuousLinearMap.mul_def, v] using this
  let u : K := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hPu : P u = u := by
    simp [u, map_smul, hPv]
  have hdiff_nonneg : 0 ≤ P - pureProj u := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hPsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint
    have hQsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_pureProj u)
    refine ⟨fun x y => ?_, fun z => ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, inner_sub_right]
      exact congrArg₂ (· - ·) (hPsa x y) (hQsa x y)
    · simp only [sub_apply, inner_sub_left]
      have hPz : ⟪P z, z⟫_ℂ = ((‖P z‖ ^ 2 : ℝ) : ℂ) := by
        have hPz_eq : ⟪P z, z⟫_ℂ = ⟪z, P z⟫_ℂ := hPsa z z
        rw [hPz_eq]
        calc
          ⟪z, P z⟫_ℂ = ⟪z, (P * P) z⟫_ℂ := by rw [hP.isIdempotentElem]
          _ = ⟪(star P) z, P z⟫_ℂ := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪P z, P z⟫_ℂ := by rw [hP.isSelfAdjoint.star_eq]
          _ = ((‖P z‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow, Complex.coe_algebraMap]
      have hQz : ⟪pureProj u z, z⟫_ℂ = ((‖⟪u, P z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        have hQz_eq : ⟪pureProj u z, z⟫_ℂ = ⟪z, pureProj u z⟫_ℂ := hQsa z z
        rw [hQz_eq, pureProj_eq_ketBra hu, ketBra_apply, inner_smul_right]
        have hinner : ⟪u, z⟫_ℂ = ⟪u, P z⟫_ℂ := by
          calc
            ⟪u, z⟫_ℂ = ⟪P u, z⟫_ℂ := by rw [hPu]
            _ = ⟪(star P) u, z⟫_ℂ := by rw [hP.isSelfAdjoint.star_eq]
            _ = ⟪u, P z⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        have hconj : ⟪z, u⟫_ℂ = conj ⟪u, P z⟫_ℂ := by
          rw [← hinner, inner_conj_symm]
        rw [hconj, hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hPz, hQz, ← Complex.ofReal_sub]
      have hcs : ‖⟪u, P z⟫_ℂ‖ ≤ ‖P z‖ := by
        simpa [hu] using norm_inner_le_norm u (P z)
      have hsq : ‖⟪u, P z⟫_ℂ‖ ^ 2 ≤ ‖P z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      exact_mod_cast sub_nonneg.mpr hsq
  let b := stdOrthonormalBasis ℂ K
  have htr_diff : 0 ≤ (LinearMap.trace ℂ K (P - pureProj u).toLinearMap).re := by
    rw [LinearMap.trace_eq_sum_inner (P - pureProj u).toLinearMap b, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    exact (Complex.le_def.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hdiff_nonneg).inner_nonneg_right (b i))).1
  have hdecomp : P = pureProj u + (P - pureProj u) := by abel
  have htr_sum : LinearMap.trace ℂ K P.toLinearMap =
      LinearMap.trace ℂ K (pureProj u).toLinearMap +
        LinearMap.trace ℂ K (P - pureProj u).toLinearMap := by
    conv_lhs => rw [hdecomp]
    rw [ContinuousLinearMap.toLinearMap_add, map_add]
  rw [htr_sum, Complex.add_re,
    trace_pureProj (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)), Complex.one_re]
  linarith

/-- No PVM with all nonzero effects can take
values in `B(K)` when `dim K < |Y|`. -/
theorem not_isPVM_of_finrank_lt_card {K Y : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype Y]
    (hlt : Module.finrank ℂ K < Fintype.card Y) {F : Y → (K →L[ℂ] K)}
    (hF0 : ∀ y : Y, F y ≠ 0) :
    ¬ IsPVM F := by
  intro hpvm
  have hsum : LinearMap.trace ℂ K (1 : K →L[ℂ] K).toLinearMap =
      ∑ y : Y, LinearMap.trace ℂ K (F y).toLinearMap := by
    rw [← hpvm.sum_eq_one, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hre := congr_arg Complex.re hsum
  rw [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.trace_id,
    Complex.natCast_re, Complex.re_sum] at hre
  have hge : (Fintype.card Y : ℝ) ≤ ∑ y : Y, (LinearMap.trace ℂ K (F y).toLinearMap).re := by
    calc
      (Fintype.card Y : ℝ) = ∑ _y : Y, (1 : ℝ) := by simp
      _ ≤ ∑ y : Y, (LinearMap.trace ℂ K (F y).toLinearMap).re :=
        Finset.sum_le_sum fun y _ => one_le_re_trace_of_isStarProjection (hpvm.1 y) (hF0 y)
  have hlt_real : (Module.finrank ℂ K : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast hlt
  linarith

/-- On any nontrivial
finite-dimensional Hilbert space `K` with `dim K < |G|`, there is no `G`-covariant PVM indexed
by `G`. -/
theorem not_isCovariantPOVM_isPVM_of_finrank_lt_card {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K] [Nontrivial K]
    (U : G →* unitary (K →L[ℂ] K)) (hlt : Module.finrank ℂ K < Fintype.card G)
    {F : G → (K →L[ℂ] K)} (hcov : ∀ g k : G, conjAction U g (F k) = F (g * k)) :
    ¬ IsPVM F := by
  intro hpvm
  have hex : ∃ g₀ : G, F g₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hsum := hpvm.sum_eq_one
    simp_rw [h, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  obtain ⟨g₀, hg₀⟩ := hex
  refine not_isPVM_of_finrank_lt_card hlt (fun g => ?_) hpvm
  intro hg
  have hconj := hcov (g * g₀⁻¹) g₀
  rw [inv_mul_cancel_right, hg] at hconj
  exact hg₀ ((conjAction U (g * g₀⁻¹)).injective (hconj.trans (map_zero _).symm))

end FinitePullback

end PullbackPOVM

/-! ### Proposition 5 (`prop: yen_E_factor`): Factorisation of `yen^E` through `av_H` -/

section StabilizerTwirl

variable (G : Type*) {H_S : Type*} [Group G]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]

/-- The `H`-twirl map `av_H : B(H_S) → B(H_S)^H`, `A ↦ (1 / |H|) ∑_{h ∈ H} U_S(h) A U_S(h)*`. -/
noncomputable def stabilizerTwirl (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (H : Subgroup G) [Fintype H] (A : H_S →L[ℂ] H_S) : H_S →L[ℂ] H_S :=
  ((Fintype.card H : ℝ)⁻¹ : ℂ) • ∑ h : H, conjAction U_S h.1 A

theorem stabilizerTwirl_def (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (H : Subgroup G) [Fintype H] (A : H_S →L[ℂ] H_S) :
    stabilizerTwirl G U_S H A =
      ((Fintype.card H : ℝ)⁻¹ : ℂ) • ∑ h : H, conjAction U_S h.1 A := by
  unfold stabilizerTwirl; rfl

theorem stabilizerTwirl_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (H : Subgroup G) [Fintype H] (A : H_S →L[ℂ] H_S) :
    stabilizerTwirl G U_S H A ∈ invariantSubalgebra U_S H := by
  rw [mem_invariantSubalgebra_iff]
  intro k hk
  rw [stabilizerTwirl_def, map_smul, map_sum]
  congr 1
  have hterm : ∀ h : H, conjAction U_S k (conjAction U_S h.1 A) =
      conjAction U_S ((⟨k, hk⟩ : H) * h).1 A := by
    intro h
    change (conjAction U_S k) ((conjAction U_S h.1) A) = (conjAction U_S (k * h.1)) A
    rw [map_mul]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨k, hk⟩ : H)) (fun h : H => conjAction U_S h.1 A)

/-- The `H`-twirl linear map `av_H : B(H_S) →ₗ[ℂ] B(H_S)^H`. -/
noncomputable def stabilizerTwirlLM (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (H : Subgroup G) [Fintype H] :
    (H_S →L[ℂ] H_S) →ₗ[ℂ] invariantSubalgebra U_S H where
  toFun A := ⟨stabilizerTwirl G U_S H A, stabilizerTwirl_mem_invariantSubalgebra G U_S H A⟩
  map_add' A B := by
    apply Subtype.ext
    change stabilizerTwirl G U_S H (A + B) = stabilizerTwirl G U_S H A + stabilizerTwirl G U_S H B
    simp only [stabilizerTwirl_def, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    apply Subtype.ext
    change stabilizerTwirl G U_S H (c • A) = c • stabilizerTwirl G U_S H A
    simp only [stabilizerTwirl_def, map_smul, ← Finset.smul_sum, smul_comm c]

@[simp]
theorem stabilizerTwirlLM_coe (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (H : Subgroup G) [Fintype H] (A : H_S →L[ℂ] H_S) :
    (stabilizerTwirlLM G U_S H A).1 = stabilizerTwirl G U_S H A := rfl

end StabilizerTwirl

section YenPullback

variable (G : Type*) {H_S X : Type*} [Group G] [MulAction G X]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [Fintype G] [Fintype X] [DecidableEq X]

/-- Raw operator `yen^E(A) = ∑_{g ∈ G} U_S(g) A U_S(g)* ⊗ E_g` for `A ∈ B(H_S)`. -/
noncomputable def yenPullbackOp (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : H_S →L[ℂ] H_S) :
    HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X) :=
  ∑ g : G, HilbertTensor.mapL (conjAction U_S g A) (pullbackPOVM G x g)

theorem yenPullbackOp_def (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : H_S →L[ℂ] H_S) :
    yenPullbackOp G U_S x A =
      ∑ g : G, HilbertTensor.mapL (conjAction U_S g A) (pullbackPOVM G x g) := by
  unfold yenPullbackOp; rfl

theorem yenPullbackOp_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : H_S →L[ℂ] H_S) :
    yenPullbackOp G U_S x A ∈ invariantSubalgebra (diagTensorRep U_S) ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro k _
  rw [yenPullbackOp_def, map_sum]
  have hterm : ∀ g : G,
      conjAction (diagTensorRep U_S) k
        (HilbertTensor.mapL (conjAction U_S g A) (pullbackPOVM G x g)) =
      HilbertTensor.mapL (conjAction U_S (k * g) A) (pullbackPOVM G x (k * g)) := by
    intro g
    rw [conjAction_diagTensorRepGen_mapL, covariant_pullbackPOVM G x k g]
    congr 1
    change (conjAction U_S k) ((conjAction U_S g) A) = (conjAction U_S (k * g)) A
    rw [map_mul]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft k)
    (fun g => HilbertTensor.mapL (conjAction U_S g A) (pullbackPOVM G x g))

/-- Linearity (`+`) of `yenPullbackOp`. -/
theorem yenPullbackOp_add (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A B : H_S →L[ℂ] H_S) :
    yenPullbackOp G U_S x (A + B) = yenPullbackOp G U_S x A + yenPullbackOp G U_S x B := by
  simp only [yenPullbackOp_def, map_add, HilbertTensor.mapL_add_left, Finset.sum_add_distrib]

/-- Scalar linearity of `yenPullbackOp`. -/
theorem yenPullbackOp_smul (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (c : ℂ) (A : H_S →L[ℂ] H_S) :
    yenPullbackOp G U_S x (c • A) = c • yenPullbackOp G U_S x A := by
  simp only [yenPullbackOp_def, map_smul, HilbertTensor.mapL_smul_left, Finset.smul_sum]

/-- The pullback relativisation map `yen^E : B(H_S) →ₗ[ℂ] (B(H_S) ⊗ B(L²(X)))^G`. -/
noncomputable def yenPullback (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) :
    (H_S →L[ℂ] H_S) →ₗ[ℂ] invariantSubalgebra (diagTensorRep (X := X) U_S) ⊤ where
  toFun A := ⟨yenPullbackOp G U_S x A, yenPullbackOp_mem_invariantSubalgebra G U_S x A⟩
  map_add' A B := Subtype.ext (yenPullbackOp_add G U_S x A B)
  map_smul' c A := Subtype.ext (yenPullbackOp_smul G U_S x c A)

@[simp]
theorem yenPullback_coe (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) (A : H_S →L[ℂ] H_S) :
    (yenPullback G U_S x A).1 = yenPullbackOp G U_S x A :=
  rfl

/-- Factorisation `yen^E(A) = yen_x(av_H(A))` for all `A ∈ B(H_S)`, i.e. `yen^E = yen_x ∘ av_H`. -/
theorem yenPullback_eq_yen_comp_stabilizerTwirl [MulAction.IsPretransitive G X]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) (A : H_S →L[ℂ] H_S) :
    yenPullback G U_S x A = yen U_S x (stabilizerTwirlLM G U_S (MulAction.stabilizer G x) A) := by
  apply Subtype.ext
  rw [yenPullback_coe, yen_coe, yenPullbackOp_def, yenOp_def]
  let H := MulAction.stabilizer G x
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => p.1.out * p.2.1
      invFun := fun g =>
        ⟨QuotientGroup.mk g,
          ⟨(QuotientGroup.mk (s := H) g).out⁻¹ * g,
            QuotientGroup.leftRel_apply.mp
              (Quotient.exact (Quotient.out_eq' (QuotientGroup.mk (s := H) g)))⟩⟩
      left_inv := fun ⟨q, h⟩ => by
        have hq : QuotientGroup.mk (s := H) (q.out * h.1) = q := by
          conv_rhs => rw [← Quotient.out_eq' q]
          exact Quotient.sound (QuotientGroup.leftRel_apply.mpr (by simp [inv_mem h.2]))
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only
        rw [hq, inv_mul_cancel_left]
      right_inv := fun g => mul_inv_cancel_left _ g }
  have hsum : (∑ g : G, HilbertTensor.mapL (conjAction U_S g A) (pullbackPOVM G x g)) =
      ∑ q : G ⧸ H, ∑ h : H,
        HilbertTensor.mapL (conjAction U_S (q.out * h.1) A) (pullbackPOVM G x (q.out * h.1)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq_lift : Quotient.liftOn' q
      (fun g => HilbertTensor.mapL
        (conjAction U_S g (stabilizerTwirlLM G U_S H A).1) (canonicalProj (g • x)))
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        have hsmul : g₁ • x = g₂ • x := by
          have h1 : (g₁⁻¹ * g₂) • x = x := hmem
          rw [mul_smul, inv_smul_eq_iff] at h1
          exact h1.symm
        rw [conjAction_eq_of_smul_eq U_S x (stabilizerTwirlLM G U_S H A).2 hsmul, hsmul]) =
      HilbertTensor.mapL (conjAction U_S q.out (stabilizerTwirl G U_S H A))
        (canonicalProj (q.out • x)) := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  rw [hq_lift]
  have hterm : ∀ h : H,
      HilbertTensor.mapL (conjAction U_S (q.out * h.1) A) (pullbackPOVM G x (q.out * h.1)) =
      HilbertTensor.mapL
        (((Fintype.card H : ℝ)⁻¹ : ℂ) • conjAction U_S q.out (conjAction U_S h.1 A))
        (canonicalProj (q.out • x)) := by
    intro h
    have hsmul : (q.out * h.1) • x = q.out • x := by
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.2]
    rw [pullbackPOVM_def, hsmul, HilbertTensor.mapL_smul_right,
      HilbertTensor.mapL_smul_left]
    congr 2
    change (conjAction U_S (q.out * h.1)) A = (conjAction U_S q.out) ((conjAction U_S h.1) A)
    rw [map_mul]; rfl
  simp_rw [hterm]
  have hadd : ∀ s : Finset H,
      (∑ h ∈ s, HilbertTensor.mapL
        (((Fintype.card H : ℝ)⁻¹ : ℂ) • conjAction U_S q.out (conjAction U_S h.1 A))
        (canonicalProj (q.out • x))) =
      HilbertTensor.mapL
        (∑ h ∈ s, ((Fintype.card H : ℝ)⁻¹ : ℂ) • conjAction U_S q.out (conjAction U_S h.1 A))
        (canonicalProj (q.out • x)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_left, ih]
  rw [hadd]
  congr 1
  rw [stabilizerTwirl_def, map_smul, map_sum, Finset.smul_sum]

/-- For any section `s : X → G` with `s y • x = y`, `yen^E(A)` expands as
`∑ y : X, U_S(s y) ((1/|H|) ∑_{h ∈ H} U_S(h) A U_S(h)*) U_S(s y)* ⊗ P_y`. -/
theorem yenPullbackOp_eq_sum_orbit [MulAction.IsPretransitive G X]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) (A : H_S →L[ℂ] H_S)
    (s : X → G) (hs : ∀ y : X, s y • x = y) :
    yenPullbackOp G U_S x A =
      ∑ y : X,
        HilbertTensor.mapL
          (conjAction U_S (s y) (stabilizerTwirl G U_S (MulAction.stabilizer G x) A))
          (canonicalProj y) := by
  have h := congr_arg Subtype.val (yenPullback_eq_yen_comp_stabilizerTwirl G U_S x A)
  rw [yenPullback_coe, yen_coe,
    yenOp_eq_sum_orbit U_S x (stabilizerTwirlLM G U_S (MulAction.stabilizer G x) A) s hs] at h
  exact h

/-- Restricting `yen^E(A)` to the localised frame state `P_x` recovers the `H`-twirl `av_H(A)`
(so non-`H`-invariant statistics can never arise). -/
theorem restrictionMap_canonicalProj_yenPullbackOp [MulAction.IsPretransitive G X]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) (A : H_S →L[ℂ] H_S) :
    restrictionMap (canonicalProj x) (yenPullbackOp G U_S x A) =
      stabilizerTwirl G U_S (MulAction.stabilizer G x) A := by
  have h := congr_arg Subtype.val (yenPullback_eq_yen_comp_stabilizerTwirl G U_S x A)
  rw [yenPullback_coe, yen_coe] at h
  rw [h, restrictionMap_canonicalProj_yenOp, stabilizerTwirlLM_coe]

end YenPullback

/-! ### Coherent State Systems (`sec: coherent`) -/

section CoherentStates

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- The coherent state vector `Ẽ(g) = δ_{gH} = δ_{g • x} ∈ L²(X)`. -/
noncomputable def coherentVec (x : X) (g : G) : l2Space X := basisVec (g • x)

theorem coherentVec_def (x : X) (g : G) :
    coherentVec G x g = basisVec (g • x) := rfl

@[simp]
theorem norm_coherentVec (x : X) (g : G) :
    ‖coherentVec G x g‖ = 1 :=
  norm_basisVec (g • x)

/-- Left `G`-action on coherent state vectors: `U_R(k) |gH⟩ = |kgH⟩`. -/
theorem frameRep_coherentVec (x : X) (k g : G) :
    (frameRep k).1 (coherentVec G x g) = coherentVec G x (k * g) := by
  rw [coherentVec_def, coherentVec_def, frameRep_basisVec, mul_smul]

/-- Orbit generation from the base vector `|eH⟩`: `|gH⟩ = U_R(g) |eH⟩`. -/
theorem coherentVec_eq_frameRep_one (x : X) (g : G) :
    coherentVec G x g = (frameRep g).1 (coherentVec G x 1) := by
  rw [frameRep_coherentVec, mul_one]

/-- The stabiliser of `|eH⟩` under `U_R` is `H = G_x`. -/
theorem stabilizer_coherentVec_one (x : X) (k : G) :
    (frameRep k).1 (coherentVec G x 1) = coherentVec G x 1 ↔ k ∈ MulAction.stabilizer G x := by
  rw [frameRep_coherentVec, mul_one, coherentVec_def, coherentVec_def, one_smul]
  refine ⟨fun h => ?_, fun hk => by rw [hk]⟩
  have heval := congr_fun (congr_arg (⇑) h) (k • x)
  simp only [basisVec_apply, ↓reduceIte] at heval
  by_contra hkx
  have hk' : k • x ≠ x := hkx
  simp [hk'] at heval

/-- A system of coherent states `Ẽ(g) = |gH⟩` is *complete* (De Bièvre–Giacomini–et al., p. 11)
if the stabiliser of each `|gH⟩` under `U_R` is trivial. -/
def IsCompleteCoherentStates (x : X) : Prop :=
  ∀ g k : G, (frameRep k).1 (coherentVec G x g) = coherentVec G x g → k = 1

theorem isCompleteCoherentStates_def (x : X) :
    IsCompleteCoherentStates G x ↔
      ∀ g k : G, (frameRep k).1 (coherentVec G x g) = coherentVec G x g → k = 1 := Iff.rfl

@[simp]
theorem isCompleteCoherentStates_iff (x : X) :
    IsCompleteCoherentStates G x ↔
      ∀ g k : G, (frameRep k).1 (coherentVec G x g) = coherentVec G x g → k = 1 := Iff.rfl

/-- A system of coherent states `Ẽ(g) = |gH⟩` is *incomplete* (De Bièvre–Giacomini–et al., p. 11)
if the stabiliser of `|eH⟩` (or equivalently some `|gH⟩`) under `U_R` contains a non-identity
group element (`¬ IsCompleteCoherentStates G x`). -/
def IsIncompleteCoherentStates (x : X) : Prop :=
  ∃ g k : G, k ≠ 1 ∧ (frameRep k).1 (coherentVec G x g) = coherentVec G x g

theorem isIncompleteCoherentStates_def (x : X) :
    IsIncompleteCoherentStates G x ↔
      ∃ g k : G, k ≠ 1 ∧ (frameRep k).1 (coherentVec G x g) = coherentVec G x g := Iff.rfl

@[simp]
theorem isIncompleteCoherentStates_iff_not_complete (x : X) :
    IsIncompleteCoherentStates G x ↔ ¬ IsCompleteCoherentStates G x := by
  simp only [IsIncompleteCoherentStates, IsCompleteCoherentStates, not_forall]
  refine ⟨fun ⟨g, k, hne, hk⟩ => ⟨g, k, hk, hne⟩, fun ⟨g, k, hk, hne⟩ => ⟨g, k, hne, hk⟩⟩

/-- A system of coherent states `Ẽ(g) = |gH⟩` is *ideal* if distinct coherent state vectors
`|g₁H⟩` and `|g₂H⟩` (`g₁ ≠ g₂`) are orthogonal. -/
def IsIdealCoherentStates (x : X) : Prop :=
  ∀ g₁ g₂ : G, g₁ ≠ g₂ → ⟪coherentVec G x g₁, coherentVec G x g₂⟫_ℂ = 0

theorem isIdealCoherentStates_def (x : X) :
    IsIdealCoherentStates G x ↔
      ∀ g₁ g₂ : G, g₁ ≠ g₂ → ⟪coherentVec G x g₁, coherentVec G x g₂⟫_ℂ = 0 := Iff.rfl

@[simp]
theorem isIdealCoherentStates_iff (x : X) :
    IsIdealCoherentStates G x ↔
      ∀ g₁ g₂ : G, g₁ ≠ g₂ → ⟪coherentVec G x g₁, coherentVec G x g₂⟫_ℂ = 0 := Iff.rfl

section FiniteCoherentStates

variable [MulAction.IsPretransitive G X] [Fintype G]

private theorem tfae_five {P₁ P₂ P₃ P₄ P₅ Q : Prop}
    (h₁ : P₁ ↔ Q) (h₂ : P₂ ↔ Q) (h₃ : P₃ ↔ Q) (h₄ : P₄ ↔ Q) (h₅ : P₅ ↔ Q) :
    [P₁, P₂, P₃, P₄, P₅].TFAE := by
  refine List.tfae_of_forall (b := Q) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

/-- For a finite transitive `G`-space `X` with base point `x ∈ X`, pullback POVM `E`, and coherent
state system `Ẽ(g) = |gH⟩`, the following five conditions are equivalent:
1. The reference frame `X` is a principal homogeneous space;
2. `H = G_x` is trivial;
3. The POVM `E` is a PVM;
4. The system of coherent states `Ẽ` is *complete*;
5. The system of coherent states `Ẽ` is *ideal*. -/
theorem coherentStates_tfae (x : X) :
    [IsRegular G X,
      MulAction.stabilizer G x = ⊥,
      IsPVM (pullbackPOVM G x),
      IsCompleteCoherentStates G x,
      IsIdealCoherentStates G x].TFAE := by
  classical
  have h12 : IsRegular G X ↔ MulAction.stabilizer G x = ⊥ :=
    (pullbackPOVM_tfae G x).out 1 2
  have h32 : IsPVM (pullbackPOVM G x) ↔ MulAction.stabilizer G x = ⊥ :=
    ((pullbackPOVM_tfae G x).out 2 3).symm
  have h42 : IsCompleteCoherentStates G x ↔ MulAction.stabilizer G x = ⊥ := by
    refine ⟨fun hcomp => ?_, fun hbot g k hk => ?_⟩
    · ext k
      simp only [Subgroup.mem_bot]
      refine ⟨fun hk => hcomp 1 k ((stabilizer_coherentVec_one G x k).mpr hk),
        fun hk => hk ▸ (MulAction.stabilizer G x).one_mem⟩
    · have hk' : g⁻¹ * k * g ∈ MulAction.stabilizer G x := by
        rw [← stabilizer_coherentVec_one G x, frameRep_coherentVec, mul_one]
        have hk0 : (frameRep k).1 (coherentVec G x g) = coherentVec G x g := hk
        have hstep : (frameRep g⁻¹).1 ((frameRep k).1 (coherentVec G x g)) =
            (frameRep g⁻¹).1 (coherentVec G x g) := congrArg (frameRep g⁻¹).1 hk0
        rw [frameRep_coherentVec, frameRep_coherentVec, frameRep_coherentVec,
          inv_mul_cancel, ← mul_assoc] at hstep
        exact hstep
      have h1 : g⁻¹ * k * g = 1 := by
        rw [hbot, Subgroup.mem_bot] at hk'
        exact hk'
      calc
        k = g * (g⁻¹ * k * g) * g⁻¹ := by simp [mul_assoc]
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by simp
  have h52 : IsIdealCoherentStates G x ↔ MulAction.stabilizer G x = ⊥ := by
    refine ⟨fun hideal => ?_, fun hbot g₁ g₂ hne => ?_⟩
    · ext k
      simp only [Subgroup.mem_bot]
      refine ⟨fun hk => ?_, fun hk => hk ▸ (MulAction.stabilizer G x).one_mem⟩
      by_contra hk1
      have horth := hideal k 1 hk1
      rw [coherentVec_def, coherentVec_def, one_smul, MulAction.mem_stabilizer_iff.mp hk,
        inner_basisVec_left, basisVec_apply] at horth
      simp at horth
    · rw [coherentVec_def, coherentVec_def, inner_basisVec_left, basisVec_apply]
      have hne_smul : g₁ • x ≠ g₂ • x := by
        intro heq
        have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x := by
          rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
        have h1 : g₂⁻¹ * g₁ = 1 := by
          rw [hbot, Subgroup.mem_bot] at hmem
          exact hmem
        exact hne (inv_mul_eq_one.mp h1).symm
      rw [ite_eq_right_iff]
      intro h
      exact absurd h hne_smul
  exact tfae_five h12 Iff.rfl h32 h42 h52

/-- If any of the five conditions in `coherentStates_tfae` fails, then the coherent state system
`Ẽ` is *incomplete* (`IsIncompleteCoherentStates G x`). -/
theorem coherentStates_incomplete_tfae (x : X) :
    [¬ IsRegular G X,
      MulAction.stabilizer G x ≠ ⊥,
      ¬ IsPVM (pullbackPOVM G x),
      IsIncompleteCoherentStates G x,
      ¬ IsIdealCoherentStates G x].TFAE := by
  have ht := coherentStates_tfae G x
  have h14 : ¬ IsRegular G X ↔ IsIncompleteCoherentStates G x := by
    rw [isIncompleteCoherentStates_iff_not_complete]
    exact not_congr (ht.out 1 4)
  have h24 : MulAction.stabilizer G x ≠ ⊥ ↔ IsIncompleteCoherentStates G x := by
    rw [isIncompleteCoherentStates_iff_not_complete]
    exact not_congr (ht.out 2 4)
  have h34 : ¬ IsPVM (pullbackPOVM G x) ↔ IsIncompleteCoherentStates G x := by
    rw [isIncompleteCoherentStates_iff_not_complete]
    exact not_congr (ht.out 3 4)
  have h54 : ¬ IsIdealCoherentStates G x ↔ IsIncompleteCoherentStates G x := by
    rw [isIncompleteCoherentStates_iff_not_complete]
    exact not_congr (ht.out 5 4)
  exact tfae_five h14 h24 h34 Iff.rfl h54

/-- Scaled resolution of the identity for coherent state projections:
`∑_{g ∈ G} |gH⟩⟨gH| = |H| • 𝕀`. -/
theorem sum_pureProj_coherentVec (x : X) :
    (∑ g : G, pureProj (coherentVec G x g)) =
      (Fintype.card (MulAction.stabilizer G x) : ℂ) • (1 : l2Space X →L[ℂ] l2Space X) :=
  sum_canonicalProj_orbit G x

/-- Scaled resolution of the identity in Dirac ket-bra form:
`∑_{g ∈ G} |gH⟩⟨gH| = |H| • 𝕀`. -/
theorem sum_ketBra_coherentVec (x : X) :
    (∑ g : G, ketBra (coherentVec G x g) (coherentVec G x g)) =
      (Fintype.card (MulAction.stabilizer G x) : ℂ) • (1 : l2Space X →L[ℂ] l2Space X) := by
  have heq : ∀ g : G, ketBra (coherentVec G x g) (coherentVec G x g) =
      pureProj (coherentVec G x g) := fun g =>
    (pureProj_eq_ketBra (norm_coherentVec G x g)).symm
  simp_rw [heq]
  exact sum_pureProj_coherentVec G x

omit [MulAction.IsPretransitive G X] in
/-- Coherent state projection identity `|gH⟩⟨gH| = |H| • E_g`. -/
theorem pureProj_coherentVec_eq_card_smul_pullbackPOVM (x : X) (g : G) :
    pureProj (coherentVec G x g) =
      (Fintype.card (MulAction.stabilizer G x) : ℂ) • pullbackPOVM G x g := by
  rw [pullbackPOVM_def, smul_smul]
  have hne : (Fintype.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    have : Nonempty (MulAction.stabilizer G x) := ⟨⟨1, (MulAction.stabilizer G x).one_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Fintype.card (MulAction.stabilizer G x) : ℂ) *
      ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hne, Complex.ofReal_one]
  rw [hmul, one_smul]
  rfl

omit [MulAction.IsPretransitive G X] in
/-- Relation between the pullback POVM `E_g` and the coherent state projection `|gH⟩⟨gH|`:
`E_g = |H|⁻¹ • |gH⟩⟨gH|`. -/
theorem pullbackPOVM_eq_smul_pureProj_coherentVec (x : X) (g : G) :
    pullbackPOVM G x g =
      ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) •
        pureProj (coherentVec G x g) :=
  rfl

omit [MulAction.IsPretransitive G X] in
/-- Dirac ket-bra form of `E_g = |H|⁻¹ • |Ẽ_g⟩⟨Ẽ_g|`. -/
theorem pullbackPOVM_eq_smul_ketBra_coherentVec (x : X) (g : G) :
    pullbackPOVM G x g =
      ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) •
        ketBra (coherentVec G x g) (coherentVec G x g) := by
  rw [pullbackPOVM_eq_smul_pureProj_coherentVec, pureProj_eq_ketBra (norm_coherentVec G x g)]

end FiniteCoherentStates

end CoherentStates

end Papers.arxiv_2302_05354
