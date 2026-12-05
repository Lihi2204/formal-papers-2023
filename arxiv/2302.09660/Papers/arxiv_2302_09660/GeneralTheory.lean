module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Papers.arxiv_2302_09660.ConstructionsAndExamples
public import Papers.arxiv_2302_09660.Defs
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# General Structural Obstructions and Cohomology Theorems

This module formalizes the general structural theorems of Section 2 of Ait Brik and Boucetta
(`arXiv:2302.09660v1`) governing symplectic and $k$-symplectic structures on quadratic Lie algebras:

1. **Jacobson's invertible-derivation theorem and nilpotency of symplectic quadratic Lie algebras**
   (`isNilpotent_of_injective_derivation`, `isNilpotent_of_symplecticStructure`).
2. **Center obstructions** (`isEmpty_kSymplectic_of_subsingleton_h2_of_center_ne_bot`,
   `skewDerivation_center_eq_zero_of_finrank_eq_one`,
   `isEmpty_kSymplectic_of_finrank_center_eq_one`).
3. **Orthogonal complement of the derived ideal and solvable center nonvanishing**
   (`orthogonal_derivedSeries_one_eq_center`, `center_ne_bot_of_isSolvable_of_nontrivial`).
4. **Abelianity of $n$-dimensional quadratic nilpotent $(n-1)$-symplectic Lie algebras**
   (`isLieAbelian_of_dim_sub_one_symplectic`).
5. **Main cohomological linear independence theorem and corollaries**
   (`KSymplecticStructure.linearIndependent_cohomologyClass`,
   `KSymplecticStructure.not_nondegenerate_subalg_of_finrank_h2_lt`,
   `KSymplecticStructure.subalg_degenerate_of_subsingleton_h2`,
   `KSymplecticStructure.subalg_degenerate_killingForm_of_isSemisimple`).
6. **Vanishing of $H^2(T^*\mathfrak{g})$ for simple and Killing Lie algebras**
   (`subsingleton_secondCohomology_cotangent_of_isKilling`,
   `subsingleton_secondCohomology_cotangent_of_isSimple`).

## Source correspondence

* Proposition `\ref{nosym}` (`main.tex:380-383`), Proposition `\ref{center}` (`main.tex:384-398`),
  Remark `\ref{rem}` (`main.tex:401-405`), Proposition `\ref{nilpotent}` (`main.tex:407-412`),
  Theorem `\ref{main}` (`main.tex:416-428`), Corollary `\ref{co1}` (`main.tex:433-434`),
  algebraic part of Corollary `\ref{co2}` (`main.tex:436-438`), and Theorem `\ref{h2}`
  (`main.tex:443-454`).

## Formalization Notes

* In the proof of Theorem `\ref{h2}` (`main.tex:453`), the authors assert without qualification
  that the complexification $\mathfrak{g}^{\mathbb{C}}$ of a real simple Lie algebra $\mathfrak{g}$
  is simple (which fails when $\mathfrak{g}$ is already a complex simple Lie algebra viewed over
  $\mathbb{R}$, such as $\mathfrak{so}(3, 1) \cong \mathfrak{sl}(2, \mathbb{C})_{\mathbb{R}}$).
  The conclusion $H^2(T^*\mathfrak{g}) = 0$ holds unconditionally for every Lie algebra with
  nondegenerate Killing form in characteristic zero (and hence for all real simple Lie algebras):
  for $A = \pi_\# \circ \kappa^\flat$, adjoint equivariance yields
  $\mathrm{ad}(A u) = \mathrm{ad}(u) \circ A = A \circ \mathrm{ad}(u)$, so $\kappa(A u, v) =
  \mathrm{tr}(\mathrm{ad}(u) \circ A \circ \mathrm{ad}(v)) = \kappa(u, A v)$ while alternation of
  $\pi$ gives $\kappa(A u, v) = -\kappa(u, A v)$, forcing $A = 0$ directly over the base field.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Module

/-! ### Jacobson's theorem and symplectic quadratic Lie algebras -/

section SymplecticNilpotent

/-- Any finite-dimensional Lie algebra over a field of characteristic zero admitting an injective
(equivalently bijective) derivation is nilpotent. -/
theorem isNilpotent_of_injective_derivation {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) (hD : Function.Injective D) :
    LieRing.IsNilpotent L := by
  let R := LieAlgebra.radical K L
  let N := TauCeti.LieAlgebra.nilradical K L
  have hNR : N ≤ R := TauCeti.LieAlgebra.nilradical_le_radical K L
  have hDR : ∀ x ∈ R.toSubmodule, D.toLinearMap x ∈ R.toSubmodule := fun x hx ↦
    hNR (D.apply_mem_nilradical_of_mem_radical hx)
  let DR : R.toSubmodule →ₗ[K] R.toSubmodule := D.toLinearMap.restrict hDR
  have hDR_inj : Function.Injective DR := fun x y hxy ↦
    Subtype.ext (hD (congrArg Subtype.val hxy))
  have hDR_surj : Function.Surjective DR := LinearMap.injective_iff_surjective.mp hDR_inj
  have hRN : R = N := by
    refine le_antisymm (fun x hx ↦ ?_) hNR
    obtain ⟨y, hy⟩ := hDR_surj ⟨x, hx⟩
    have hx_eq : x = D y.1 := (congrArg Subtype.val hy).symm
    rw [hx_eq]
    exact D.apply_mem_nilradical_of_mem_radical y.2
  let Q := L ⧸ R
  let DQ_lin : Q →ₗ[K] Q := R.toSubmodule.mapQ R.toSubmodule D.toLinearMap
    fun x hx ↦ hDR x hx
  have hDQ_mk : ∀ x : L, DQ_lin (R.mkQ x) = R.mkQ (D x) := fun _ ↦ rfl
  let DQ : LieDerivation K Q Q :=
    { DQ_lin with
      leibniz' x y := by
        obtain ⟨u, rfl⟩ := R.surjective_mkQ x
        obtain ⟨v, rfl⟩ := R.surjective_mkQ y
        have hl := D.leibniz' u v
        change D ⁅u, v⁆ = ⁅u, D v⁆ - ⁅v, D u⁆ at hl
        change DQ_lin (R.mkQ ⁅u, v⁆) = ⁅R.mkQ u, DQ_lin (R.mkQ v)⁆ - ⁅R.mkQ v, DQ_lin (R.mkQ u)⁆
        rw [hDQ_mk, hDQ_mk, hDQ_mk, hl, map_sub, R.mkQ.map_lie, R.mkQ.map_lie] }
  have hDQ_inj : Function.Injective DQ := by
    intro q₁ q₂ hq12
    have hq : DQ (q₁ - q₂) = 0 := by rw [map_sub, hq12, sub_self]
    obtain ⟨x, hx_mk⟩ := R.surjective_mkQ (q₁ - q₂)
    have hDx : D x ∈ R := by
      rw [← R.mkQ_ker, LieHom.mem_ker, ← hDQ_mk]
      change DQ (R.mkQ x) = 0
      rwa [hx_mk]
    obtain ⟨r, hr⟩ := hDR_surj ⟨D x, hDx⟩
    have hxr : x = r.1 := hD (congrArg Subtype.val hr).symm
    have hmk0 : R.mkQ x = 0 := by
      rw [← LieHom.mem_ker, R.mkQ_ker, hxr]
      exact r.2
    exact sub_eq_zero.mp (hx_mk ▸ hmk0)
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_inner DQ
  have hz0 : z = 0 := by
    apply hDQ_inj
    have hzz : DQ z = 0 := by
      rw [← hz, LieDerivation.inner_apply_apply, lie_self]
    rw [hzz, map_zero]
  have hR_top : R = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← R.mkQ_ker, LieHom.mem_ker]
    apply hDQ_inj
    rw [map_zero, ← hz, hz0, LieDerivation.inner_apply_apply, lie_zero]
  have hN_top : N = ⊤ := hRN.symm.trans hR_top
  exact (TauCeti.LieAlgebra.nilradical_eq_top_iff K L).mp hN_top

/-- Any finite-dimensional quadratic real Lie algebra admitting a symplectic structure is
nilpotent. -/
theorem isNilpotent_of_symplecticStructure {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B]
    (S : SymplecticStructure L) :
    LieRing.IsNilpotent L := by
  let D := skewDerivationOfCocycle B S.form S.isCocycle
  refine isNilpotent_of_injective_derivation D.1 ?_
  intro u v huv
  have hdiff : D.1 (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hker : u - v ∈ LinearMap.ker S.form := by
    rw [LinearMap.mem_ker]
    ext w
    rw [LinearMap.zero_apply, ← bilinForm_skewDerivationOfCocycle_apply B S.form S.isCocycle]
    change B (D.1 (u - v)) w = 0
    rw [hdiff, map_zero, LinearMap.zero_apply]
  rw [S.ker_eq_bot, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- In particular, no nontrivial finite-dimensional semisimple real Lie algebra carries a
symplectic structure. -/
theorem isEmpty_symplecticStructure_of_isSemisimple (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [Nontrivial L] :
    IsEmpty (SymplecticStructure L) := by
  refine ⟨fun S ↦ ?_⟩
  have hnil : LieRing.IsNilpotent L := isNilpotent_of_symplecticStructure (killingForm ℝ L) S
  have hsolv : LieAlgebra.IsSolvable L := inferInstance
  have hrad_top : LieAlgebra.radical ℝ L = ⊤ := LieAlgebra.radical_eq_top_of_isSolvable ℝ L
  have hrad_bot : LieAlgebra.radical ℝ L = ⊥ := LieAlgebra.HasTrivialRadical.radical_eq_bot
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hx_bot : x ∈ (⊥ : LieIdeal ℝ L).toSubmodule := by
    change x ∈ (⊥ : LieIdeal ℝ L)
    rw [← hrad_bot, hrad_top]
    exact LieSubmodule.mem_top x
  rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hx_bot
  exact hx hx_bot

end SymplecticNilpotent

/-! ### Center obstructions and solvable quadratic Lie algebras -/

section CenterAndSolvable

/-- Every Lie derivation stabilizes the center of a Lie algebra. -/
lemma derivation_mem_center {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) {z : L} (hz : z ∈ LieAlgebra.center K L) :
    D z ∈ LieAlgebra.center K L := by
  rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
  intro x
  have hl := D.leibniz' x z
  change D ⁅x, z⁆ = ⁅x, D z⁆ - ⁅z, D x⁆ at hl
  have hzx : ⁅z, D x⁆ = 0 := by rw [← lie_skew z (D x), hz (D x), neg_zero]
  rw [hz x, map_zero, hzx, sub_zero] at hl
  exact hl.symm

/-- If $H^2(L) = 0$ and $Z(L) \neq \{0\}$, then `L` admits no $k$-symplectic structure for any `k`
(in particular when `(L, B)` is a quadratic Lie algebra with $H^2(L) = 0$ and nontrivial center). -/
theorem isEmpty_kSymplectic_of_subsingleton_h2_of_center_ne_bot {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [Subsingleton (SecondCohomology ℝ L)]
    (hZ : LieAlgebra.center ℝ L ≠ ⊥) (k : ℕ) :
    IsEmpty (KSymplecticStructure k L) := by
  refine ⟨fun S ↦ ?_⟩
  have hZ' : (LieAlgebra.center ℝ L).toSubmodule ≠ ⊥ := by
    intro h
    exact hZ ((LieSubmodule.toSubmodule_eq_bot _).mp h)
  obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ'
  have hz_ker : z ∈ ⨅ α, LinearMap.ker (S.forms α) := by
    rw [Submodule.mem_iInf]
    intro α
    have h0 : (S.isCocycle α).cohomologyClass = 0 := Subsingleton.elim _ _
    obtain ⟨ξ, hξ⟩ := (S.isCocycle α).cohomologyClass_eq_zero_iff.mp h0
    rw [LinearMap.mem_ker]
    ext v
    have hzv : ⁅z, v⁆ = 0 := by
      rw [← lie_skew z v, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz v, neg_zero]
    simp [hξ, hzv]
  rw [S.iInf_ker_eq_bot, Submodule.mem_bot] at hz_ker
  exact hzne hz_ker

/-- On a quadratic Lie algebra `(L, B)` whose center is 1-dimensional and `B`-nondegenerate, every
`B`-skew-symmetric derivation vanishes identically on `Z(L)`. -/
theorem skewDerivation_center_eq_zero_of_finrank_eq_one {K L : Type*} [Field K] [NeZero (2 : K)]
    [LieRing L] [LieAlgebra K L] (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B]
    (hdimZ : Module.finrank K (LieAlgebra.center K L) = 1)
    (hndZ : (B.restrict (LieAlgebra.center K L).toSubmodule).Nondegenerate)
    (D : skewDerivations B) {z : L} (hz : z ∈ LieAlgebra.center K L) :
    D.1 z = 0 := by
  let Z : Submodule K L := (LieAlgebra.center K L).toSubmodule
  have hdimZ' : Module.finrank K Z = 1 := hdimZ
  have _ : FiniteDimensional K Z := Module.finite_of_finrank_eq_succ hdimZ'
  let bZ : Module.Basis (Fin 1) K Z := (Module.finBasis K Z).reindex (finCongr hdimZ')
  let e₀ : Z := bZ 0
  have he₀_ne : e₀ ≠ 0 := bZ.ne_zero 0
  have hBe₀ : B e₀.1 e₀.1 ≠ 0 := by
    intro h0
    apply he₀_ne
    refine hndZ.1 e₀ fun w ↦ ?_
    have hw : w = bZ.repr w 0 • e₀ := by
      simpa [Finset.univ_unique] using (bZ.sum_repr w).symm
    rw [hw]
    change B e₀.1 (bZ.repr w 0 • e₀.1) = 0
    rw [map_smul, smul_eq_mul, h0, mul_zero]
  have hDe₀_mem : D.1 e₀.1 ∈ Z := derivation_mem_center D.1 e₀.2
  let De₀Z : Z := ⟨D.1 e₀.1, hDe₀_mem⟩
  have hDe₀_smul : D.1 e₀.1 = bZ.repr De₀Z 0 • e₀.1 := by
    have h := (bZ.sum_repr De₀Z).symm
    simpa [Finset.univ_unique] using congrArg Subtype.val h
  have hskew0 : B (D.1 e₀.1) e₀.1 = 0 := by
    rw [← bilinFormOfSkewDerivation_apply]
    exact (isLieTwoCocycle_bilinFormOfSkewDerivation B D).apply_self e₀.1
  rw [hDe₀_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hskew0
  have hc0 : bZ.repr De₀Z 0 = 0 := (mul_eq_zero.mp hskew0).resolve_right hBe₀
  have hDe₀_zero : D.1 e₀.1 = 0 := by rw [hDe₀_smul, hc0, zero_smul]
  have hz_smul : z = bZ.repr ⟨z, hz⟩ 0 • e₀.1 := by
    have h := (bZ.sum_repr ⟨z, hz⟩).symm
    simpa [Finset.univ_unique] using congrArg Subtype.val h
  rw [hz_smul, map_smul, hDe₀_zero, smul_zero]

/-- If `(L, B)` is a quadratic real Lie algebra whose center is 1-dimensional and `B`-nondegenerate,
then `L` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplectic_of_finrank_center_eq_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B]
    (hdimZ : Module.finrank ℝ (LieAlgebra.center ℝ L) = 1)
    (hndZ : (B.restrict (LieAlgebra.center ℝ L).toSubmodule).Nondegenerate) (k : ℕ) :
    IsEmpty (KSymplecticStructure k L) := by
  refine ⟨fun S ↦ ?_⟩
  let Z : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
  have hZ_ne : Z ≠ ⊥ := by
    intro h
    have hdimZ' : Module.finrank ℝ Z = 1 := hdimZ
    rw [h, finrank_bot] at hdimZ'
    exact Nat.zero_ne_one hdimZ'
  obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ_ne
  have hz_ker : z ∈ ⨅ α, LinearMap.ker (S.skewDerivation B α).1.toLinearMap := by
    rw [Submodule.mem_iInf]
    intro α
    rw [LinearMap.mem_ker]
    exact skewDerivation_center_eq_zero_of_finrank_eq_one B hdimZ hndZ (S.skewDerivation B α) hz
  rw [S.iInf_ker_skewDerivation_eq_bot B, Submodule.mem_bot] at hz_ker
  exact hzne hz_ker

/-- On any quadratic Lie algebra `(L, B)`, the `B`-orthogonal complement of `[L, L]` equals the
center `Z(L)`. -/
theorem orthogonal_derivedSeries_one_eq_center {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] :
    B.orthogonal (derivedSeries K L 1).toSubmodule = (LieAlgebra.center K L).toSubmodule := by
  ext z
  rw [B.mem_orthogonal_iff]
  change (∀ u ∈ (derivedSeries K L 1).toSubmodule, B u z = 0) ↔ z ∈ LieAlgebra.center K L
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hz x
    refine hB.separatingLeft _ fun y ↦ ?_
    have hxy : ⁅x, y⁆ ∈ (derivedSeries K L 1).toSubmodule :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    rw [hB.lieInvariant x z y, hB.isSymm.eq z ⁅x, y⁆, hz ⁅x, y⁆ hxy, neg_zero]
  · intro hz u hu
    have hspan : (derivedSeries K L 1).toSubmodule =
        Submodule.span K {b | ∃ x y : L, ⁅x, y⁆ = b} := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule]
      exact LieAlgebra.coe_derivedSeries_one_eq K L
    rw [hspan] at hu
    refine Submodule.span_induction (p := fun w _ ↦ B w z = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hu
    rintro _ ⟨x, y, rfl⟩
    have hi := hB.lieInvariant x z y
    rw [hz x, map_zero, LinearMap.zero_apply] at hi
    rw [hB.isSymm.eq ⁅x, y⁆ z]
    exact neg_eq_zero.mp hi.symm

/-- Every nontrivial finite-dimensional solvable quadratic Lie algebra has a nonzero center. -/
theorem center_ne_bot_of_isSolvable_of_nontrivial {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L] [Nontrivial L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] :
    LieAlgebra.center K L ≠ ⊥ := by
  intro hZ
  have horth : B.orthogonal (derivedSeries K L 1).toSubmodule = ⊥ := by
    rw [orthogonal_derivedSeries_one_eq_center B, hZ, LieSubmodule.bot_toSubmodule]
  have hfin := B.finrank_orthogonal hB.nondegenerate (derivedSeries K L 1).toSubmodule
  rw [horth, finrank_bot] at hfin
  have hle : Module.finrank K (derivedSeries K L 1).toSubmodule ≤ Module.finrank K L :=
    Submodule.finrank_le _
  have heq : Module.finrank K (derivedSeries K L 1).toSubmodule = Module.finrank K L := by omega
  have htop_sub : (derivedSeries K L 1).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq heq
  have htop1 : derivedSeries K L 1 = ⊤ :=
    (LieSubmodule.toSubmodule_inj _ _).mp (htop_sub.trans (LieSubmodule.top_toSubmodule).symm)
  have htop_all : ∀ m : ℕ, derivedSeries K L m = ⊤ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
      change ⁅derivedSeries K L m, derivedSeries K L m⁆ = ⊤
      rw [ih]
      exact htop1
  obtain ⟨m, hm⟩ := LieAlgebra.IsSolvable.solvable (R := K) (L := L)
  have hbot_top : (⊤ : LieIdeal K L) = ⊥ := (htop_all m).symm.trans hm
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hx0 : x ∈ (⊥ : LieIdeal K L).toSubmodule := hbot_top ▸ LieSubmodule.mem_top x
  rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hx0
  exact hx hx0

end CenterAndSolvable

/-! ### Quadratic nilpotent $(n-1)$-symplectic Lie algebras are abelian -/

section NilpotentDimSubOne

/-- An $n$-dimensional quadratic nilpotent real Lie algebra admitting an $(n - 1)$-symplectic
structure is necessarily abelian. -/
theorem isLieAbelian_of_dim_sub_one_symplectic {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing.IsNilpotent L] [FiniteDimensional ℝ L] (B : LinearMap.BilinForm ℝ L)
    [hB : IsQuadraticLieForm B] {n : ℕ} (hn : Module.finrank ℝ L = n)
    (S : KSymplecticStructure (n - 1) L) :
    IsLieAbelian L := by
  have hk_pos : 0 < n - 1 := S.hk
  have hn_ge2 : 2 ≤ n := by omega
  have hrf : S.rankFactor = 1 := by
    have h := S.finrank_eq
    have h1 : n - 1 + 1 = n := by omega
    rw [hn, h1] at h
    nlinarith
  let H : Submodule ℝ L := S.subalg.toSubmodule
  let Hperp : Submodule ℝ L := B.orthogonal H
  have hdimH : Module.finrank ℝ H = n - 1 := by
    change Module.finrank ℝ S.subalg = n - 1
    rw [S.finrank_subalg, hrf, one_mul]
  have hdimHperp : Module.finrank ℝ Hperp = 1 := by
    rw [B.finrank_orthogonal hB.nondegenerate H, hn, hdimH]
    omega
  have hstab : ∀ u ∈ S.subalg, ∀ w ∈ Hperp, ⁅u, w⁆ ∈ Hperp := by
    intro u hu w hw
    rw [B.mem_orthogonal_iff]
    intro y hy
    rw [hB.isSymm.eq y ⁅u, w⁆, hB.lieInvariant.apply_lie_cyclic hB.isSymm y u w]
    exact (B.mem_orthogonal_iff.mp hw) ⁅y, u⁆ (S.subalg.lie_mem hy hu)
  have _ : FiniteDimensional ℝ Hperp := Module.finite_of_finrank_eq_succ hdimHperp
  let bP : Module.Basis (Fin 1) ℝ Hperp := (Module.finBasis ℝ Hperp).reindex (finCongr hdimHperp)
  let w₀ : Hperp := bP 0
  have hw₀_ne : (w₀ : L) ≠ 0 := fun h ↦ bP.ne_zero 0 (Subtype.ext h)
  have hH_Hperp_zero : ∀ u ∈ S.subalg, ∀ w ∈ Hperp, ⁅u, w⁆ = 0 := by
    intro u hu w hw
    let uw₀ : Hperp := ⟨⁅u, w₀.1⁆, hstab u hu w₀.1 w₀.2⟩
    let c : ℝ := bP.repr uw₀ 0
    have huw₀ : ⁅u, w₀.1⁆ = c • w₀.1 := by
      have h := (bP.sum_repr uw₀).symm
      simpa [c, w₀, Finset.univ_unique] using congrArg Subtype.val h
    have hpow : ∀ r : ℕ, ((LieModule.toEnd ℝ L L u) ^ r) w₀.1 = (c ^ r) • w₀.1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul,
          LieModule.toEnd_apply_apply, huw₀, smul_smul, pow_succ]
    obtain ⟨m, hm⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ L L u
    have hcm : (c ^ m) • w₀.1 = 0 := by
      rw [← hpow m, hm, LinearMap.zero_apply]
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcm).resolve_right hw₀_ne)
    have huw₀_zero : ⁅u, w₀.1⁆ = 0 := by rw [huw₀, hc0, zero_smul]
    have hw_smul : w = bP.repr ⟨w, hw⟩ 0 • w₀.1 := by
      have h := (bP.sum_repr ⟨w, hw⟩).symm
      simpa [w₀, Finset.univ_unique] using congrArg Subtype.val h
    rw [hw_smul, lie_smul, huw₀_zero, smul_zero]
  have hH_abelian : ∀ x ∈ S.subalg, ∀ y ∈ S.subalg, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    have hmem : ⁅x, y⁆ ∈ ⨅ α, LinearMap.ker (S.skewDerivation B α).1.toLinearMap := by
      rw [Submodule.mem_iInf]
      intro α
      rw [LinearMap.mem_ker]
      let Dα := (S.skewDerivation B α).1
      have hl := Dα.leibniz' x y
      change Dα ⁅x, y⁆ = ⁅x, Dα y⁆ - ⁅y, Dα x⁆ at hl
      change Dα ⁅x, y⁆ = 0
      rw [hl]
      have hDy : Dα y ∈ Hperp := S.skewDerivation_mem_orthogonal B α hy
      have hDx : Dα x ∈ Hperp := S.skewDerivation_mem_orthogonal B α hx
      rw [hH_Hperp_zero x hx _ hDy, hH_Hperp_zero y hy _ hDx, sub_self]
    rwa [S.iInf_ker_skewDerivation_eq_bot B, Submodule.mem_bot] at hmem
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, hn] at hdimH
    omega
  obtain ⟨e, he⟩ : ∃ e : L, e ∉ H := by
    by_contra! hall
    exact hH_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hlt : H < H ⊔ (ℝ ∙ e) := lt_of_le_of_ne le_sup_left fun heq ↦
    he (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
  have hfin_lt : Module.finrank ℝ H < Module.finrank ℝ ↥(H ⊔ (ℝ ∙ e)) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le : Module.finrank ℝ ↥(H ⊔ (ℝ ∙ e)) ≤ Module.finrank ℝ L := Submodule.finrank_le _
  have hsup_top : H ⊔ (ℝ ∙ e) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hH_center : ∀ x ∈ H, x ∈ LieAlgebra.center ℝ L := by
    intro x hx
    have hx_orth : x ∈ B.orthogonal (derivedSeries ℝ L 1).toSubmodule := by
      rw [B.mem_orthogonal_iff]
      intro d hd
      have hspan : (derivedSeries ℝ L 1).toSubmodule =
          Submodule.span ℝ {b | ∃ u v : L, ⁅u, v⁆ = b} := by
        rw [← LieIdeal.toLieSubalgebra_toSubmodule]
        exact LieAlgebra.coe_derivedSeries_one_eq ℝ L
      rw [hspan] at hd
      refine Submodule.span_induction (p := fun w _ ↦ B w x = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hd
      rintro _ ⟨u, v, rfl⟩
      obtain ⟨h₁, hh₁, e₁, he₁, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : u ∈ _)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp he₁
      obtain ⟨h₂, hh₂, e₂, he₂, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : v ∈ _)
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp he₂
      have hbr1 : B ⁅h₁, e⁆ x = 0 := by
        rw [hB.lieInvariant.apply_lie_cyclic hB.isSymm x h₁ e, hH_abelian x hx h₁ hh₁,
          map_zero, LinearMap.zero_apply]
      have hbr2 : B ⁅e, h₂⁆ x = 0 := by
        rw [← lie_skew e h₂, map_neg, LinearMap.neg_apply,
          hB.lieInvariant.apply_lie_cyclic hB.isSymm x h₂ e, hH_abelian x hx h₂ hh₂,
          map_zero, LinearMap.zero_apply, neg_zero]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
        hH_abelian h₁ hh₁ h₂ hh₂, zero_add, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, hbr1, hbr2]
    rw [orthogonal_derivedSeries_one_eq_center B] at hx_orth
    exact hx_orth
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨h₁, hh₁, e₁, he₁, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : u ∈ _)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp he₁
  obtain ⟨h₂, hh₂, e₂, he₂, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : v ∈ _)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp he₂
  have hc1 : ∀ w : L, ⁅h₁, w⁆ = 0 := fun w ↦ by
    rw [← lie_skew h₁ w,
      (LieModule.mem_maxTrivSubmodule ℝ L L h₁).mp (hH_center h₁ hh₁) w, neg_zero]
  have hc2 : ∀ w : L, ⁅w, h₂⁆ = 0 := fun w ↦
    (LieModule.mem_maxTrivSubmodule ℝ L L h₂).mp (hH_center h₂ hh₂) w
  simp [add_lie, lie_add, smul_lie, lie_smul, hc1, hc2]

end NilpotentDimSubOne

/-! ### Cohomological linear independence when $\mathfrak{h}$ is nondegenerate -/

section MainTheorem

/-- Finite-dimensionality of `SecondCohomology K L` for any finite-dimensional Lie algebra `L` over
a field `K`. -/
instance instFiniteDimensionalSecondCohomology {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    FiniteDimensional K (SecondCohomology K L) := by
  have _ : FiniteDimensional K (TrivialLieModule K L K) :=
    Module.Finite.equiv (TrivialLieModule.equiv K L K).symm
  infer_instance

/-- If `S` is a $k$-symplectic structure on a quadratic real Lie algebra `(L, B)` whose isotropic
subalgebra `S.subalg` is `B`-nondegenerate, then the cohomology classes `[S.forms α]` (`α : Fin k`)
are linearly independent in `SecondCohomology ℝ L`. -/
theorem KSymplecticStructure.linearIndependent_cohomologyClass {k : ℕ} {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] (B : LinearMap.BilinForm ℝ L) [hB : IsQuadraticLieForm B]
    (S : KSymplecticStructure k L)
    (hnd : (B.restrict S.subalg.toSubmodule).Nondegenerate) :
    LinearIndependent ℝ (fun α : Fin k ↦ (S.isCocycle α).cohomologyClass) := by
  let _ := S.finiteDimensional
  let H : Submodule ℝ L := S.subalg.toSubmodule
  let Hperp : Submodule ℝ L := B.orthogonal H
  have hcompl : IsCompl H Hperp := B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hnd
  have hdimHperp : Module.finrank ℝ Hperp = S.rankFactor := by
    rw [B.finrank_orthogonal hB.nondegenerate H, S.finrank_eq]
    have hH : Module.finrank ℝ H = S.rankFactor * k := S.finrank_subalg
    rw [hH, Nat.mul_add, Nat.mul_one]
    omega
  let D : Fin k → skewDerivations B := S.skewDerivation B
  have hD_off : ∀ (α β : Fin k) (h : S.subalg), h ∈ S.charSubspace α → β ≠ α →
      (D β).1 h.1 = 0 := by
    intro α β h hh hβα
    have hθ : S.thetaComp β h = 0 := (S.mem_charSubspace_iff α h).mp hh β hβα
    refine hB.separatingLeft _ fun p ↦ ?_
    rw [S.bilinForm_skewDerivation_apply B β h.1 p]
    have hp := LinearMap.congr_fun hθ (Submodule.Quotient.mk p)
    simpa using hp
  let φ : ∀ α : Fin k, S.charSubspace α →ₗ[ℝ] Hperp := fun α ↦
    { toFun h := ⟨(D α).1 h.1.1, S.skewDerivation_mem_orthogonal B α h.1.2⟩
      map_add' h₁ h₂ := Subtype.ext (by simp)
      map_smul' c h := Subtype.ext (by simp) }
  have hφ_inj : ∀ α : Fin k, Function.Injective (φ α) := by
    intro α h₁ h₂ heq
    have hsub : (D α).1 (h₁.1.1 - h₂.1.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val heq)
    have hmem_ker : h₁.1.1 - h₂.1.1 ∈ ⨅ β, LinearMap.ker (D β).1.toLinearMap := by
      rw [Submodule.mem_iInf]
      intro β
      rw [LinearMap.mem_ker]
      by_cases hβα : β = α
      · subst hβα; exact hsub
      · have hd : h₁.1 - h₂.1 ∈ S.charSubspace α := sub_mem h₁.2 h₂.2
        exact hD_off α β (h₁.1 - h₂.1) hd hβα
    rw [S.iInf_ker_skewDerivation_eq_bot B, Submodule.mem_bot] at hmem_ker
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hmem_ker))
  have hφ_surj : ∀ α : Fin k, Function.Surjective (φ α) := fun α ↦
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((S.finrank_charSubspace α).trans hdimHperp.symm)).mp (hφ_inj α)
  rw [Fintype.linearIndependent_iff]
  intro a ha α₀
  by_contra hne
  have hcob : ∑ α : Fin k, a α • (S.isCocycle α).toScalarTwoCocycle ∈
      scalarTwoCoboundary ℝ L := by
    rw [← Submodule.Quotient.mk_eq_zero, ← secondCohomologyMk_apply, map_sum]
    simpa [map_smul] using ha
  obtain ⟨f, hf⟩ := mem_scalarTwoCoboundary_iff.mp hcob
  let ξ : Module.Dual ℝ L := (TrivialLieModule.equiv ℝ L ℝ).toLinearMap.comp f
  let x : L := -(quadraticDualEquiv B).symm ξ
  have had_eq : ∀ u : L, ⁅x, u⁆ = ∑ α : Fin k, a α • (D α).1 u := by
    intro u
    refine sub_eq_zero.mp (hB.separatingLeft _ fun v ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    have h1 : B ⁅x, u⁆ v = -ξ ⁅u, v⁆ := by
      rw [← lie_skew x u, map_neg, LinearMap.neg_apply, hB.lieInvariant u x v, neg_neg]
      simp only [x, map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg (apply_quadraticDualEquiv_symm B ξ ⁅u, v⁆)
    have hfv : (scalarD₁₂Cocycle ℝ L f : ScalarTwoCochain ℝ L) u v =
        (∑ α : Fin k, a α • (S.isCocycle α).toScalarTwoCocycle).1 u v := by
      rw [hf]
    have hfv' := congrArg (TrivialLieModule.equiv ℝ L ℝ) hfv
    rw [coe_scalarD₁₂Cocycle, LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg] at hfv'
    have hsum_apply : TrivialLieModule.equiv ℝ L ℝ
        ((∑ α : Fin k, a α • (S.isCocycle α).toScalarTwoCocycle).1 u v) =
        ∑ α : Fin k, a α * B ((D α).1 u) v := by
      have hcoe : ((∑ α : Fin k, a α • (S.isCocycle α).toScalarTwoCocycle).1 :
          L →ₗ[ℝ] L →ₗ[ℝ] TrivialLieModule ℝ L ℝ) =
          ∑ α : Fin k, a α • ((S.isCocycle α).toScalarTwoCocycle.1 :
            L →ₗ[ℝ] L →ₗ[ℝ] TrivialLieModule ℝ L ℝ) := by
        ext p q
        simp
      change TrivialLieModule.equiv ℝ L ℝ
          (((∑ α : Fin k, a α • (S.isCocycle α).toScalarTwoCocycle).1 :
            L →ₗ[ℝ] L →ₗ[ℝ] TrivialLieModule ℝ L ℝ) u v) = _
      rw [hcoe, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [D, S.bilinForm_skewDerivation_apply B α u v, smul_eq_mul]
    rw [hsum_apply] at hfv'
    have hsum2 : ∑ α : Fin k, B (a α • (D α).1 u) v = ∑ α : Fin k, a α * B ((D α).1 u) v :=
      Finset.sum_congr rfl fun α _ ↦ by simp [smul_eq_mul]
    rw [h1, hsum2]
    exact sub_eq_zero.mpr hfv'
  obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ H ⊔ Hperp)
  have hth_perp : ∀ h ∈ H, ⁅t, h⁆ ∈ Hperp := by
    intro h hh
    rw [B.mem_orthogonal_iff]
    intro y hy
    rw [hB.isSymm.eq y ⁅t, h⁆, hB.lieInvariant.apply_lie_cyclic hB.isSymm y t h,
      hB.lieInvariant.apply_lie_cyclic hB.isSymm h y t]
    exact (B.mem_orthogonal_iff.mp ht) ⁅h, y⁆ (S.subalg.lie_mem hh hy)
  have hchar_eq : ∀ h : S.charSubspace α₀, a α₀ • (φ α₀ h : L) = ⁅t, h.1.1⁆ := by
    intro h
    have hx_apply := had_eq h.1.1
    have hsum_single : ∑ α : Fin k, a α • (D α).1 h.1.1 = a α₀ • (D α₀).1 h.1.1 := by
      rw [Finset.sum_eq_single α₀]
      · intro β _ hβ
        rw [hD_off α₀ β h.1 h.2 hβ, smul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ α₀))
    rw [← hzt, add_lie, hsum_single] at hx_apply
    have hzh_zero : ⁅z, h.1.1⁆ = 0 := by
      have hmem_inf : ⁅z, h.1.1⁆ ∈ H ⊓ Hperp := by
        refine ⟨S.subalg.lie_mem hz h.1.2, ?_⟩
        have heq_sub : ⁅z, h.1.1⁆ = a α₀ • (φ α₀ h : L) - ⁅t, h.1.1⁆ :=
          eq_sub_of_add_eq hx_apply
        rw [heq_sub]
        exact sub_mem (Hperp.smul_mem (a α₀) (φ α₀ h).2) (hth_perp h.1.1 h.1.2)
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    rw [hzh_zero, zero_add] at hx_apply
    exact hx_apply.symm
  have ht_ne : t ≠ 0 := by
    have hpos : 0 < Module.finrank ℝ Hperp := hdimHperp ▸ S.hrankFactor
    have hHperp_ne : Hperp ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      exact Nat.lt_irrefl 0 hpos
    obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHperp_ne
    obtain ⟨h, hh⟩ := hφ_surj α₀ ⟨w, hw⟩
    intro ht0
    have h0 := hchar_eq h
    rw [ht0, zero_lie, show (φ α₀ h : L) = w from congrArg Subtype.val hh] at h0
    exact hw_ne ((smul_eq_zero.mp h0).resolve_left hne)
  have ht_zero : t = 0 := by
    refine hB.separatingLeft t fun v ↦ ?_
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ H ⊔ Hperp)
    have hty : B t y = 0 := by
      rw [hB.isSymm.eq t y]
      exact (B.mem_orthogonal_iff.mp ht) y hy
    obtain ⟨h, hh⟩ := hφ_surj α₀ ⟨w, hw⟩
    have htw : B t w = 0 := by
      have h1 : B (a α₀ • (φ α₀ h : L)) t = 0 := by
        rw [hchar_eq h, hB.lieInvariant t h.1.1 t, lie_self, map_zero, neg_zero]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        show (φ α₀ h : L) = w from congrArg Subtype.val hh] at h1
      rw [hB.isSymm.eq t w]
      exact (mul_eq_zero.mp h1).resolve_left hne
    rw [map_add, hty, htw, add_zero]
  exact ht_ne ht_zero

/-- If `dim H²(L) < k`, then the isotropic subalgebra `S.subalg` of any $k$-symplectic structure
`S` on `(L, B)` is `B`-degenerate (`¬ (B.restrict S.subalg.toSubmodule).Nondegenerate`). -/
theorem KSymplecticStructure.not_nondegenerate_subalg_of_finrank_h2_lt {k : ℕ} {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B]
    (S : KSymplecticStructure k L)
    (hlt : Module.finrank ℝ (SecondCohomology ℝ L) < k) :
    ¬ (B.restrict S.subalg.toSubmodule).Nondegenerate := by
  let _ := S.finiteDimensional
  intro hnd
  have hli := S.linearIndependent_cohomologyClass B hnd
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Equivalent intersection form: if `dim H²(L) < k`, then `S.subalg ∩ S.subalg^⊥ ≠ ⊥`. -/
theorem KSymplecticStructure.inf_orthogonal_subalg_ne_bot_of_finrank_h2_lt {k : ℕ} {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] (B : LinearMap.BilinForm ℝ L) [hB : IsQuadraticLieForm B]
    (S : KSymplecticStructure k L)
    (hlt : Module.finrank ℝ (SecondCohomology ℝ L) < k) :
    S.subalg.toSubmodule ⊓ B.orthogonal S.subalg.toSubmodule ≠ ⊥ := by
  let _ := S.finiteDimensional
  intro hbot
  apply S.not_nondegenerate_subalg_of_finrank_h2_lt B hlt
  rw [B.restrict_nondegenerate_iff_isCompl_orthogonal hB.isRefl,
    B.isCompl_orthogonal_iff_disjoint hB.isRefl, disjoint_iff]
  exact hbot

/-- If `(L, B)` is a quadratic real Lie algebra with $H^2(L) = 0$, then the isotropic subalgebra of
every $k$-symplectic structure on `L` is `B`-degenerate (`S.subalg ∩ S.subalg^⊥ ≠ ⊥`). -/
theorem KSymplecticStructure.subalg_degenerate_of_subsingleton_h2 {k : ℕ} {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [Subsingleton (SecondCohomology ℝ L)]
    (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B] (S : KSymplecticStructure k L) :
    S.subalg.toSubmodule ⊓ B.orthogonal S.subalg.toSubmodule ≠ ⊥ := by
  let _ := S.finiteDimensional
  refine S.inf_orthogonal_subalg_ne_bot_of_finrank_h2_lt B ?_
  rw [Module.finrank_zero_of_subsingleton]
  exact S.hk

/-- On any finite-dimensional semisimple real Lie algebra `L`, the isotropic subalgebra of every
$k$-symplectic structure is degenerate with respect to `killingForm ℝ L`. -/
theorem KSymplecticStructure.subalg_degenerate_killingForm_of_isSemisimple {k : ℕ} {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (S : KSymplecticStructure k L) :
    S.subalg.toSubmodule ⊓ (killingForm ℝ L).orthogonal S.subalg.toSubmodule ≠ ⊥ :=
  S.subalg_degenerate_of_subsingleton_h2 (killingForm ℝ L)

/-- When $H^2(L) = 0$ on a finite-dimensional quadratic Lie algebra `(L, B)` in characteristic ≠ 2,
every `B`-skew-symmetric derivation `D` is inner (`∃ x : L, adSkewDerivationMap B x = D`). -/
theorem exists_eq_adSkewDerivation_of_subsingleton_h2 {K L : Type*} [Field K] [NeZero (2 : K)]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [Subsingleton (SecondCohomology K L)]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] (D : skewDerivations B) :
    ∃ x : L, adSkewDerivationMap B x = D := by
  have hsub : Subsingleton (skewDerivations B ⧸ innerSkewDerivations B) :=
    (secondCohomologyEquivSkewDerivationsQuot B).subsingleton_congr.mp inferInstance
  have hmem : D ∈ innerSkewDerivations B := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  exact (mem_innerSkewDerivations_iff B).mp hmem

end MainTheorem

/-! ### Vanishing of $H^2(T^*\mathfrak{g})$ for Killing and simple Lie algebras -/

section CotangentCohomology

/-- For any Lie algebra `L` with nondegenerate Killing form over a field `K` of characteristic
zero, the cotangent Lie algebra `T*L` has trivial second scalar cohomology $H^2(T^*L) = 0$. -/
instance subsingleton_secondCohomology_cotangent_of_isKilling {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] :
    Subsingleton (SecondCohomology K (CotangentLieAlgebra K L)) := by
  have _ : FiniteDimensional K L := TauCeti.finite_of_isKilling (R := K) (L := L)
  let G := CotangentLieAlgebra K L
  let M := CotangentLieAlgebra.metric K L
  rw [(secondCohomologyEquivSkewDerivationsQuot M).subsingleton_congr,
    Submodule.Quotient.subsingleton_iff]
  ext D
  simp only [Submodule.mem_top, iff_true, mem_innerSkewDerivations_iff]
  let fSharp : Module.Dual K L →ₗ[K] L :=
    { toFun α := (D.1 (CotangentLieAlgebra.inr α)).fst
      map_add' α β := by simp
      map_smul' c α := by simp }
  have hfSharp_alt : ∀ α β : Module.Dual K L, β (fSharp α) + α (fSharp β) = 0 := by
    intro α β
    have h := mem_skewDerivations_iff.mp D.2 (CotangentLieAlgebra.inr α)
      (CotangentLieAlgebra.inr β)
    simpa [M, fSharp] using h
  have hfSharp_equiv : ∀ (x : L) (α : Module.Dual K L), fSharp ⁅x, α⁆ = ⁅x, fSharp α⁆ := by
    intro x α
    have hbr : ⁅CotangentLieAlgebra.inl (K := K) x, CotangentLieAlgebra.inr α⁆ =
        CotangentLieAlgebra.inr ⁅x, α⁆ := by
      refine CotangentLieAlgebra.ext ?_ ?_
      · simp
      · ext w; simp
    have hl := congrArg CotangentLieAlgebra.fst
      (D.1.leibniz' (CotangentLieAlgebra.inl (K := K) x) (CotangentLieAlgebra.inr α))
    rw [hbr] at hl
    simpa [fSharp] using hl
  let κ := killingForm K L
  let Φ := quadraticDualEquiv κ
  have hΦ_equiv : ∀ x u : L, ⁅x, Φ u⁆ = Φ ⁅x, u⁆ := by
    intro x u
    ext v
    rw [Module.Dual.lie_apply]
    dsimp only [Φ, κ]
    rw [quadraticDualEquiv_apply, quadraticDualEquiv_apply,
      IsQuadraticLieForm.lieInvariant (B := killingForm K L) x u v]
  let A : L →ₗ[K] L := fSharp.comp Φ.toLinearMap
  have hA_lie : ∀ x u : L, A ⁅x, u⁆ = ⁅x, A u⁆ := fun x u ↦ by
    change fSharp (Φ ⁅x, u⁆) = ⁅x, fSharp (Φ u)⁆
    rw [← hΦ_equiv, hfSharp_equiv]
  have hA_ad1 : ∀ u : L, LieModule.toEnd K L L (A u) = (LieModule.toEnd K L L u).comp A := by
    intro u
    ext y
    simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    rw [← lie_skew (A u) y, ← hA_lie y u, ← map_neg, lie_skew u y, hA_lie u y]
  have hA_ad2 : ∀ u : L, LieModule.toEnd K L L (A u) = A.comp (LieModule.toEnd K L L u) := by
    intro u
    ext y
    simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    rw [← lie_skew (A u) y, ← hA_lie y u, ← map_neg, lie_skew u y]
  have hA_zero : A = 0 := by
    ext u
    refine (IsQuadraticLieForm.separatingLeft (B := κ)) (A u) fun v ↦ ?_
    have hskew_κ : κ (A u) v + κ u (A v) = 0 := by
      have h := hfSharp_alt (Φ u) (Φ v)
      dsimp only [Φ] at h
      rw [quadraticDualEquiv_apply, quadraticDualEquiv_apply] at h
      change κ v (A u) + κ u (A v) = 0 at h
      rwa [(IsQuadraticLieForm.isSymm (B := κ)).eq v (A u)] at h
    have hsymm_κ : κ (A u) v = κ u (A v) := by
      change LieModule.traceForm K L L (A u) v = LieModule.traceForm K L L u (A v)
      rw [LieModule.traceForm_apply_apply, LieModule.traceForm_apply_apply,
        hA_ad1 u, hA_ad2 v, LinearMap.comp_assoc]
    rw [← hsymm_κ] at hskew_κ
    have h2 : (2 : K) * κ (A u) v = 0 := by linear_combination hskew_κ
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
  have hfSharp_zero : ∀ α : Module.Dual K L, (D.1 (CotangentLieAlgebra.inr α)).fst = 0 := by
    intro α
    have h := LinearMap.congr_fun hA_zero (Φ.symm α)
    simpa [A, fSharp] using h
  let D₁ : LieDerivation K L L :=
    { toFun u := (D.1 (CotangentLieAlgebra.inl u)).fst
      map_add' u v := by simp
      map_smul' c u := by simp
      leibniz' u v := by
        simp }
  obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner D₁
  let x₀ : L := -m
  have hD₁_eq : ∀ u : L, (D.1 (CotangentLieAlgebra.inl u)).fst = ⁅x₀, u⁆ := by
    intro u
    change D₁ u = ⁅-m, u⁆
    rw [← hm, LieDerivation.inner_apply_apply, neg_lie]
    exact (lie_skew u m).symm
  have hD_inr : ∀ α : Module.Dual K L,
      D.1 (CotangentLieAlgebra.inr (K := K) α) =
        ⁅CotangentLieAlgebra.inl (K := K) x₀, CotangentLieAlgebra.inr (K := K) α⁆ := by
    intro α
    refine CotangentLieAlgebra.ext (by simp [hfSharp_zero α]) ?_
    ext v
    have hskew := mem_skewDerivations_iff.mp D.2 (CotangentLieAlgebra.inr (K := K) α)
      (CotangentLieAlgebra.inl (K := K) v)
    simp only [M, CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.snd_inl, CotangentLieAlgebra.fst_inr, CotangentLieAlgebra.snd_inr,
      hfSharp_zero α, map_zero, add_zero, hD₁_eq v] at hskew
    simp only [CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.snd_inl, CotangentLieAlgebra.fst_inr, CotangentLieAlgebra.snd_inr,
      LinearMap.zero_apply, add_zero]
    linear_combination hskew
  let E : skewDerivations M := D - adSkewDerivationMap M (CotangentLieAlgebra.inl (K := K) x₀)
  have hE_inr : ∀ α : Module.Dual K L, E.1 (CotangentLieAlgebra.inr (K := K) α) = 0 := by
    intro α
    simp [E, hD_inr α]
  have hE_inl_fst : ∀ u : L, (E.1 (CotangentLieAlgebra.inl (K := K) u)).fst = 0 := by
    intro u
    simp [E, hD₁_eq u]
  let ω : LinearMap.BilinForm K L :=
    { toFun u := (E.1 (CotangentLieAlgebra.inl (K := K) u)).snd
      map_add' u v := by ext w; simp
      map_smul' c u := by ext w; simp }
  have hω_skew : ∀ u v : L, ω u v + ω v u = 0 := by
    intro u v
    have h := mem_skewDerivations_iff.mp E.2 (CotangentLieAlgebra.inl (K := K) u)
      (CotangentLieAlgebra.inl (K := K) v)
    simpa [M, ω] using h
  have hω_leib : ∀ u v w : L, ω ⁅u, v⁆ w = -ω v ⁅u, w⁆ + ω u ⁅v, w⁆ := by
    intro u v w
    simp [ω]
  have hω_coc : IsLieTwoCocycle ω :=
    { isAlt u := by
        have h := hω_skew u u
        have h2 : (2 : K) * ω u u = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
      cocycle_cyclic u v w := by
        rw [hω_leib u v w]
        have hs1 := hω_skew ⁅v, w⁆ u
        have hs2 := hω_skew ⁅w, u⁆ v
        have hw : ω v ⁅u, w⁆ = ω ⁅w, u⁆ v := by
          rw [← lie_skew u w, map_neg]
          linear_combination -hs2
        rw [hw]
        linear_combination hs1 }
  have hω_zero : hω_coc.cohomologyClass = 0 := Subsingleton.elim _ _
  obtain ⟨ξ₀, hξ₀⟩ := hω_coc.cohomologyClass_eq_zero_iff.mp hω_zero
  refine ⟨CotangentLieAlgebra.inl (K := K) x₀ + CotangentLieAlgebra.inr (K := K) (-ξ₀), ?_⟩
  apply Subtype.ext
  refine LieDerivation.ext fun z ↦ ?_
  have hz : z = CotangentLieAlgebra.inl (K := K) z.fst +
      CotangentLieAlgebra.inr (K := K) z.snd :=
    CotangentLieAlgebra.ext (by simp) (by simp)
  let c₀ := CotangentLieAlgebra.inl (K := K) x₀ + CotangentLieAlgebra.inr (K := K) (-ξ₀)
  have hinl : (adSkewDerivationMap M c₀).1 (CotangentLieAlgebra.inl (K := K) z.fst) =
      D.1 (CotangentLieAlgebra.inl (K := K) z.fst) := by
    refine CotangentLieAlgebra.ext ?_ ?_
    · simp [c₀, hD₁_eq z.fst]
    · ext v
      have hE_snd : (D.1 (CotangentLieAlgebra.inl (K := K) z.fst)).snd v = -ξ₀ ⁅z.fst, v⁆ := by
        have hv := LinearMap.congr_fun (congrFun (congrArg DFunLike.coe hξ₀) z.fst) v
        simpa [ω, E] using hv
      simp only [c₀, coe_adSkewDerivationMap_apply, add_lie, CotangentLieAlgebra.snd_add,
        LinearMap.add_apply, CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
        CotangentLieAlgebra.snd_inl, CotangentLieAlgebra.fst_inr, CotangentLieAlgebra.snd_inr,
        LinearMap.zero_apply, neg_zero, zero_add, LinearMap.neg_apply, hE_snd]
  have hinr : (adSkewDerivationMap M c₀).1 (CotangentLieAlgebra.inr (K := K) z.snd) =
      D.1 (CotangentLieAlgebra.inr (K := K) z.snd) := by
    have h0 : ⁅CotangentLieAlgebra.inr (K := K) (-ξ₀),
        CotangentLieAlgebra.inr (K := K) z.snd⁆ = 0 :=
      CotangentLieAlgebra.ext (by simp) (by ext v; simp)
    simp only [c₀, coe_adSkewDerivationMap_apply, add_lie, h0, add_zero, hD_inr z.snd]
  conv_lhs => rw [hz, map_add, hinl, hinr]
  conv_rhs => rw [hz, map_add]

/-- For any finite-dimensional simple Lie algebra `L` over a field `K` of characteristic zero
(in particular over `ℝ`), $H^2(T^*L) = 0$. -/
theorem subsingleton_secondCohomology_cotangent_of_isSimple (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L] :
    Subsingleton (SecondCohomology K (CotangentLieAlgebra K L)) :=
  inferInstance

end CotangentCohomology

end Papers.arxiv_2302_09660

end
