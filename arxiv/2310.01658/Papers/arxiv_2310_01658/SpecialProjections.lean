module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.SpecialVarieties

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Papers.arxiv_2310_01658.RealAxisZeros
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Coordinate Projections, Broadness, and `Γ`-Freeness Counterexample

Formalization of Remark 2.24 (coordinate projections of `Γ`-weakly special examples), the
counterexample `V = {X₁ = 1} ⊆ ℂ²` to the claim at line 581 that `Γ`-freeness implies no constant
coordinates, and the dominant-projection implications at lines 606–608 of Sebastian Eterović and
Adele Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».projCoords_isGammaWeaklySpecial_univ`,
  `Papers.«arxiv-2310.01658».projCoords_isGammaWeaklySpecial_diagonal`,
  `Papers.«arxiv-2310.01658».projCoords_isGammaWeaklySpecial_singleton`,
  `Papers.«arxiv-2310.01658».projCoords_isGammaWeaklySpecial_shiftOne`,
  `Papers.«arxiv-2310.01658».projCoords_isGammaWeaklySpecial_coordHyperplane`: Remark 2.24.
- `Papers.«arxiv-2310.01658».isGammaFree_verticalLine`,
  `Papers.«arxiv-2310.01658».exists_isGammaFree_constCoord`: counterexample to line 581.
- `Papers.«arxiv-2310.01658».isBroad_of_dominant_firstProj`,
  `Papers.«arxiv-2310.01658».not_subset_ratLinear_of_dominant_firstProj`: dominant `π₁` implies
  broadness and avoidance of nontrivial `ℚ`-linear `X`-hyperplanes (lines 606–608).

## Source correspondence

- Remark 2.24 (`transAMS.tex`, lines 588–590): `projCoords_isGammaWeaklySpecial_*`.
- Section 2.3 (`transAMS.tex`, line 581 & lines 606–608): `isGammaFree_verticalLine`,
  `isBroad_of_dominant_firstProj`, `not_subset_ratLinear_of_dominant_firstProj`.

## Formalization notes

- Disproves the claim at `transAMS.tex`:581 that `IsGammaFree V` implies `V` has no constant
  coordinates (`isGammaFree_verticalLine`, `exists_isGammaFree_constCoord`); see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_01658

open Set Filter MvPolynomial
open scoped Cardinal Topology

/-- Coordinate projection of `ℂ^n`: for any strictly increasing `idx : Fin l → Fin n`,
`projCoords idx  Set.univ` is `Γ`-weakly special. -/
theorem projCoords_isGammaWeaklySpecial_univ {n l : ℕ}
    (idx : Fin l → Fin n) (hidx : StrictMono idx) :
    IsGammaWeaklySpecial (projCoords idx '' (Set.univ : Set (Fin n → ℂ))) := by
  classical
  have himg : projCoords idx '' (Set.univ : Set (Fin n → ℂ)) = Set.univ := by
    ext y; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    refine ⟨fun i ↦ if h : i ∈ Set.range idx then y h.choose else 0, Set.mem_univ _, ?_⟩
    ext k
    have hk : idx k ∈ Set.range idx := ⟨k, rfl⟩
    simp only [projCoords_apply, dite_eq_left hk]
    congr 1
    exact hidx.injective hk.choose_spec
  rw [himg]
  exact (isGammaSpecial_univ l).1

/-- Coordinate projection of the diagonal: for $0 < \ell$ and any `idx : Fin l → Fin n`,
the projection of `diagonalVariety n` is `diagonalVariety l`, hence $\Gamma$-weakly special. -/
theorem projCoords_isGammaWeaklySpecial_diagonal {n l : ℕ} (hl : 0 < l)
    (idx : Fin l → Fin n) :
    IsGammaWeaklySpecial (projCoords idx '' diagonalVariety n) := by
  have himg : projCoords idx '' diagonalVariety n = diagonalVariety l := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩ i j; exact hx _ _
    · intro hy
      refine ⟨fun _ ↦ y ⟨0, hl⟩, fun _ _ ↦ rfl, ?_⟩
      ext k; exact (hy k ⟨0, hl⟩).symm
  rw [himg]
  exact (isGammaSpecial_diagonal hl).1

/-- Coordinate projection of a singleton: for $0 < \ell$, the projection of $\{z\}$ is
$\{z \circ \mathbf{i}\}$, hence $\Gamma$-weakly special. -/
theorem projCoords_isGammaWeaklySpecial_singleton {n l : ℕ} (hl : 0 < l)
    (idx : Fin l → Fin n) (z : Fin n → ℂ) :
    IsGammaWeaklySpecial (projCoords idx '' ({z} : Set (Fin n → ℂ))) := by
  rw [Set.image_singleton]
  exact isGammaWeaklySpecial_singleton hl (projCoords idx z)

/-- Coordinate projection of $W = \{X_2 = X_1 + 1\} \subseteq \mathbb{C}^2$: every nonempty
coordinate projection $\mathrm{pr}_{\mathbf{i}}(W)$ ($0 < \ell$) is $\Gamma$-weakly special in
$\mathbb{C}^\ell$. -/
theorem projCoords_isGammaWeaklySpecial_shiftOne {l : ℕ} (hl : 0 < l)
    (idx : Fin l → Fin 2) (hidx : StrictMono idx) :
    IsGammaWeaklySpecial (projCoords idx '' shiftOneVariety) := by
  have hl2 : l ≤ 2 := by simpa using Fintype.card_le_of_injective idx hidx.injective
  interval_cases l
  · have h0_cases : idx 0 = 0 ∨ idx 0 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (idx 0) with h0 | ⟨j, h0⟩
      · exact Or.inl h0
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        exact Or.inr h0
    have huniv : projCoords idx '' shiftOneVariety = Set.univ := by
      ext y; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      refine ⟨![if idx 0 = 0 then y 0 else y 0 - 1,
          if idx 0 = 0 then y 0 + 1 else y 0], ?_, ?_⟩
      · rcases h0_cases with h0 | h0 <;> simp [shiftOneVariety_def, h0]
      · ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
        rcases h0_cases with h0 | h0 <;> simp [projCoords_apply, h0]
    rw [huniv]
    exact (isGammaSpecial_univ 1).1
  · have hidx_eq : idx = id := by
      have hlt : (idx 0).val < (idx 1).val := hidx (by decide)
      have h1lt : (idx 1).val < 2 := (idx 1).isLt
      have h0 : idx 0 = 0 := by ext; simp; omega
      have h1 : idx 1 = 1 := by ext; simp; omega
      ext k; fin_cases k <;> simp [h0, h1]
    have himg : projCoords idx '' shiftOneVariety = shiftOneVariety := by
      rw [hidx_eq]; ext x
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [himg]
    exact isGammaSpecial_shiftOne.1

/-- Coordinate projection of a coordinate hyperplane $\{x \mid x_k = c\}$: for any strictly
increasing `idx : Fin l → Fin n`, $\mathrm{pr}_{\mathbf{i}}(\{x \mid x_k = c\})$ is
$\Gamma$-weakly special in $\mathbb{C}^\ell$. -/
theorem projCoords_isGammaWeaklySpecial_coordHyperplane {n l : ℕ}
    (idx : Fin l → Fin n) (hidx : StrictMono idx) (k : Fin n) (c : ℂ) :
    IsGammaWeaklySpecial (projCoords idx '' {x : Fin n → ℂ | x k = c}) := by
  classical
  by_cases hmem : k ∈ Set.range idx
  · rcases hmem with ⟨j, hj⟩
    have himg : projCoords idx '' {x : Fin n → ℂ | x k = c} = {y : Fin l → ℂ | y j = c} := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        change x (idx j) = c
        rw [hj]
        exact hx
      · intro hy
        refine ⟨fun i ↦ if i = k then c else if h : i ∈ Set.range idx then y h.choose else 0,
          by simp, ?_⟩
        ext m; by_cases hm : idx m = k
        · have hmj : m = j := hidx.injective (hm.trans hj.symm)
          subst hmj; simpa [projCoords_apply, hm] using hy.symm
        · have hr : idx m ∈ Set.range idx := ⟨m, rfl⟩
          simp only [projCoords_apply, hm, ↓reduceIte, dite_eq_left hr]
          congr 1; exact hidx.injective hr.choose_spec
    rw [himg]
    exact isGammaWeaklySpecial_coordHyperplane j c
  · have himg : projCoords idx '' {x : Fin n → ℂ | x k = c} = Set.univ := by
      ext y; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      refine ⟨fun i ↦ if i = k then c else if h : i ∈ Set.range idx then y h.choose else 0,
        by simp, ?_⟩
      ext m
      have hne : idx m ≠ k := fun hmk ↦ hmem ⟨m, hmk⟩
      have hr : idx m ∈ Set.range idx := ⟨m, rfl⟩
      simp only [projCoords_apply, hne, ↓reduceIte, dite_eq_left hr]
      congr 1; exact hidx.injective hr.choose_spec
    rw [himg]
    exact (isGammaSpecial_univ l).1

/-- A $\Gamma$-free variety can still have a constant coordinate: the vertical line
$V = \{p \in \mathbb{C}^2 \mid p(\mathrm{inl}\,0) = 1\}$ has constant coordinate $X_1 = 1$, yet is
$\Gamma$-free. -/
theorem isGammaFree_verticalLine :
    IsGammaFree {p : Fin 1 ⊕ Fin 1 → ℂ | p (Sum.inl 0) = 1} := by
  classical
  let V : Set (Fin 1 ⊕ Fin 1 → ℂ) := {p | p (Sum.inl 0) = 1}
  have hV_var : IsAffineVariety V := by
    rw [isAffineVariety_iff]
    refine ⟨Ideal.span {MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext p; simp [V, sub_eq_zero]
  refine ⟨hV_var, fun W hW hGW_prop hsub ↦ ?_⟩
  have hW_ne_univ : W ≠ Set.univ := by
    rintro rfl
    have hcl_univ : gammaClosure (Set.univ : Set (Fin 1 → ℂ)) = Set.univ := by
      have hvan :
          MvPolynomial.vanishingIdeal ℂ (gammaFiberSet (Set.univ : Set (Fin 1 → ℂ))) = ⊥ := by
        rw [eq_bot_iff]; intro P hP; rw [Ideal.mem_bot]
        let f : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        let g : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
        let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.rename f P
        have hfg : g ∘ f = id := by
          ext (i | i) <;> obtain rfl : i = 0 := Subsingleton.elim i 0 <;> rfl
        have hQ0 : Q = 0 := eval_Gamma_eq_zero_imp_eq_zero Q fun z hz ↦ by
          have hmem : Sum.elim (fun _ : Fin 1 ↦ z) (fun _ : Fin 1 ↦ Complex.Gamma z) ∈
              gammaFiberSet (Set.univ : Set (Fin 1 → ℂ)) :=
            ⟨Set.mem_univ _, fun _ ↦ hz, fun _ ↦ rfl⟩
          have hev := hP _ hmem
          have hcomp : ![z, Complex.Gamma z] ∘ f =
              Sum.elim (fun _ : Fin 1 ↦ z) (fun _ : Fin 1 ↦ Complex.Gamma z) := by
            ext (i | i) <;> rfl
          simpa [Q, MvPolynomial.eval_rename, hcomp, MvPolynomial.aeval_eq_eval] using hev
        have hP' : MvPolynomial.rename g Q = P := by
          dsimp only [Q]; rw [MvPolynomial.rename_rename, hfg, MvPolynomial.rename_id_apply]
        rw [← hP', hQ0, map_zero]
      rw [gammaClosure_def, MvPolynomial.zariskiClosure_apply, hvan,
        show MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ)) =
          Set.univ from MvPolynomial.zeroLocus_bot]
    exact hGW_prop.ne hcl_univ
  rcases isAffineVariety_iff.mp hW.1 with ⟨I, rfl⟩
  let e1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦
    hW_ne_univ (by rw [hbot]; exact MvPolynomial.zeroLocus_bot)
  obtain ⟨P, hP_mem, hP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
  have heP_ne : e1 P ≠ 0 := fun h0 ↦ hP_ne (e1.injective (by simpa using h0))
  have hW_fin : (MvPolynomial.zeroLocus ℂ I).Finite := by
    let S : Set ℂ := {z : ℂ | (e1 P).IsRoot z}
    have hS_fin : S.Finite := (e1 P).roots.toFinset.finite_toSet.subset fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots heP_ne]; exact hz
    refine (hS_fin.image (fun z : ℂ ↦ fun _ : Fin 1 ↦ z)).subset fun x hx ↦ ?_
    refine ⟨x 0, ?_, by ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl⟩
    have hxP : MvPolynomial.aeval x P = 0 := (MvPolynomial.mem_zeroLocus_iff.mp hx) P hP_mem
    have hx_eq : x = fun _ : Fin 1 ↦ x 0 := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    change (e1 P).eval₂ (RingHom.id ℂ) (x 0) = 0
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℂ) (σ := Fin 1) (f := P)
      (φ := RingHom.id ℂ) (a := x 0), ← hx_eq]
    simpa [MvPolynomial.aeval_def] using hxP
  have hfib_fin : (gammaFiberSet (MvPolynomial.zeroLocus ℂ I)).Finite := by
    refine (hW_fin.image (fun x : Fin 1 → ℂ ↦
      Sum.elim x (fun i ↦ Complex.Gamma (x i)))).subset fun p ⟨hpW, _, hpG⟩ ↦ ?_
    refine ⟨firstProj p, hpW, ?_⟩
    ext (i | i) <;> [rfl; exact (hpG i).symm]
  let F := hfib_fin.toFinset
  let Q0 : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ :=
    ∏ q ∈ F, (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (q (Sum.inr 0)))
  have hQ0_van :
      Q0 ∈ MvPolynomial.vanishingIdeal ℂ (gammaFiberSet (MvPolynomial.zeroLocus ℂ I)) := by
    intro q hq
    have hqF : q ∈ F := hfib_fin.mem_toFinset.mpr hq
    have hprod : MvPolynomial.aeval q Q0 =
        ∏ r ∈ F, (q (Sum.inr 0) - r (Sum.inr 0)) := by simp [Q0, map_prod, map_sub]
    rw [hprod]
    exact Finset.prod_eq_zero hqF (sub_self _)
  have hV_sub_Q0 : V ⊆ {p | MvPolynomial.aeval p Q0 = 0} := fun p hpV ↦
    (MvPolynomial.mem_zariskiClosure_iff.mp (hsub hpV)) Q0 hQ0_van
  let R : Polynomial ℂ := ∏ q ∈ F, (Polynomial.X - Polynomial.C (q (Sum.inr 0)))
  have hR_ne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hR_roots : ∀ y : ℂ, R.IsRoot y := fun y ↦ by
    have hq := hV_sub_Q0 (show Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ y) ∈ V from rfl)
    have hprod : R.eval y = MvPolynomial.aeval
        (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ y)) Q0 := by
      simp [R, Q0, Polynomial.eval_prod, map_prod]
    simpa [Polynomial.IsRoot, hprod] using hq
  have hR_fin : {y : ℂ | R.IsRoot y}.Finite :=
    R.roots.toFinset.finite_toSet.subset fun y hy ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]; exact hy
  exact Set.infinite_univ (hR_fin.subset fun y _ ↦ hR_roots y)

/-- Explicit witness that $\Gamma$-freeness does not rule out constant coordinates: there exists
an irreducible, broad, $\Gamma$-free variety $V \subseteq \mathbb{C}^2$ with a constant
coordinate. -/
theorem exists_isGammaFree_constCoord :
    ∃ V : Set (Fin 1 ⊕ Fin 1 → ℂ),
      IsIrreducibleVariety V ∧ IsBroad V ∧ IsGammaFree V ∧
      ∃ (k : Fin 1 ⊕ Fin 1) (c : ℂ), ∀ p ∈ V, p k = c := by
  classical
  let φ : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (Sum.elim (fun _ ↦ 1) (fun _ ↦ Polynomial.X))
  let P : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ) := RingHom.ker φ.toRingHom
  let V : Set (Fin 1 ⊕ Fin 1 → ℂ) := {p | p (Sum.inl 0) = 1}
  have hV_eq : V = MvPolynomial.zeroLocus ℂ P := by
    ext p; constructor
    · intro hp0 f hf
      let ι : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1 ⊕ Fin 1) ℂ :=
        Polynomial.aeval (MvPolynomial.X (Sum.inr 0))
      have hcomp : ι.comp φ = MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ))
            (fun _ ↦ MvPolynomial.X (Sum.inr (0 : Fin 1)))) := by
        apply MvPolynomial.algHom_ext; rintro (i | i) <;> simp [φ, ι]
      have hcomp2 : (MvPolynomial.aeval p).comp (MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ))
            (fun _ ↦ MvPolynomial.X (Sum.inr (0 : Fin 1))))) = MvPolynomial.aeval p := by
        apply MvPolynomial.algHom_ext
        rintro (i | i) <;> obtain rfl : i = 0 := Subsingleton.elim i 0
        · simp [show p (Sum.inl 0) = 1 from hp0]
        · simp
      have hf0 : φ f = 0 := hf
      have hq0 : (ι.comp φ) f = 0 := by rw [AlgHom.comp_apply, hf0, map_zero]
      rw [hcomp] at hq0
      have h2 := congrArg (MvPolynomial.aeval p) hq0
      rw [map_zero, ← AlgHom.comp_apply, hcomp2] at h2
      exact h2
    · intro hp
      have hmemP : MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1 ∈ P := by
        change φ (MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1) = 0; simp [φ]
      have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hp) _ hmemP
      change p (Sum.inl 0) = 1
      simpa [sub_eq_zero] using h0
  have hP_prime : P.IsPrime := RingHom.ker_isPrime _
  have hV_irred : IsIrreducibleVariety V := by
    refine ⟨isAffineVariety_iff.mpr ⟨P, hV_eq.symm⟩, ?_⟩
    rw [hV_eq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P, hP_prime.radical]
    exact hP_prime
  have hV_broad : IsBroad V := by
    refine ⟨hV_irred.1, fun l idx hidx ↦ ?_⟩
    cases l with
    | zero =>
      have : Nontrivial (MvPolynomial (Fin 0 ⊕ Fin 0) ℂ ⧸
          MvPolynomial.vanishingIdeal ℂ (projPairCoords idx '' V)) :=
        ⟨⟨Ideal.Quotient.mk _ 1, Ideal.Quotient.mk _ 0, fun h10 ↦ by
          have hmem : (1 : MvPolynomial (Fin 0 ⊕ Fin 0) ℂ) ∈
              MvPolynomial.vanishingIdeal ℂ (projPairCoords idx '' V) := by
            simpa using Ideal.Quotient.eq_zero_iff_mem.mp h10
          have := hmem _ ⟨Sum.elim (fun _ ↦ 1) (fun _ ↦ 0), rfl, rfl⟩
          simp at this⟩⟩
      exact show ((0 : ℕ) : WithBot ℕ∞) ≤ _ from ringKrullDim_nonneg_of_nontrivial
    | succ m =>
      have hm0 : m = 0 := by
        have hlt : m + 1 ≤ 1 := by simpa using Fintype.card_le_of_injective idx hidx.injective
        omega
      subst hm0
      have hidx0 : idx 0 = 0 := Subsingleton.elim _ _
      have himg : projPairCoords idx '' V = V := by
        ext p; constructor
        · rintro ⟨q, hq, rfl⟩
          simp [V, projPairCoords_inl, hidx0, show q (Sum.inl 0) = 1 from hq]
        · intro hp; refine ⟨p, hp, ?_⟩
          ext (i | i) <;> fin_cases i <;> simp [projPairCoords_inl, projPairCoords_inr, hidx0]
      rw [himg, affineDim_def, hV_eq,
        MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P, hP_prime.radical]
      have hsurj : Function.Surjective φ := fun q ↦ ⟨Polynomial.aeval
          (MvPolynomial.X (Sum.inr (0 : Fin 1))) q, by
        induction q using Polynomial.induction_on with
        | C c => simp [φ]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n a => simp [φ]⟩
      let e : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ ⧸ P ≃+* Polynomial ℂ :=
        RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hsurj
      rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field, zero_add]
      exact le_rfl
  exact ⟨V, hV_irred, hV_broad, isGammaFree_verticalLine, Sum.inl 0, 1, fun _ hp ↦ hp⟩

/-- Negative witness for `IsGammaFree`: $\Gamma_W$ for $W = \{X_2 = X_1 + 1\}$ is not
$\Gamma$-free. -/
theorem not_isGammaFree_gammaClosure_shiftOne :
    ¬ IsGammaFree (gammaClosure shiftOneVariety) := by
  intro hfree
  refine hfree.2 shiftOneVariety isGammaSpecial_shiftOne.1 ⟨Set.subset_univ _, fun huniv ↦ ?_⟩
    (Subset.rfl)
  have hmem := huniv (Set.mem_univ (Sum.elim ![0, 0] ![0, 0]))
  rw [gammaClosure_shiftOne] at hmem
  have h1 := hmem.1
  simp at h1

/-- Negative witness for `IsGammaSpecial`: $\{\pi\} \subseteq \mathbb{C}$ is
$\Gamma$-weakly special (as a singleton) but not $\Gamma$-special, because $\pi$ is transcendental
over $\mathbb{Q}$. -/
theorem not_isGammaSpecial_singleton_pi :
    ¬ IsGammaSpecial ({fun _ : Fin 1 ↦ (Real.pi : ℂ)} : Set (Fin 1 → ℂ)) := by
  intro hsp
  have hprop : ({fun _ : Fin 1 ↦ (Real.pi : ℂ)} : Set (Fin 1 → ℂ)) ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun hsub ↦ by
      have := congrFun (hsub (Set.mem_univ 0)) 0
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp this.symm)⟩
  rcases isDefinedOverAlgBar_iff.mp (hsp.2 hprop).1 with ⟨I, hI⟩
  let e : MvPolynomial (Fin 1) (algebraicClosure ℚ ℂ) ≃ₐ[algebraicClosure ℚ ℂ]
      Polynomial (algebraicClosure ℚ ℂ) :=
    MvPolynomial.uniqueAlgEquiv (algebraicClosure ℚ ℂ) (Fin 1)
  have hI_alg : IsAlgebraic ℚ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, by
      intro h0
      have := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) h0
      norm_num at this, by simp⟩
  have hpi_not_alg : ¬ IsAlgebraic ℚ (Real.pi : ℂ) := fun hpi ↦
    Complex.transcendental_rat_I_mul_pi (hI_alg.mul hpi)
  have hI0 : I = ⊥ := by
    rw [eq_bot_iff]; intro P hP; rw [Ideal.mem_bot]
    by_contra hP0
    have heP0 : e P ≠ 0 := fun h0 ↦ hP0 (e.injective (by simpa using h0))
    have hev : Polynomial.aeval (Real.pi : ℂ)
        (Polynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) (e P)) = 0 := by
      have hp0 := (hI ▸ Set.mem_singleton (fun _ : Fin 1 ↦ (Real.pi : ℂ))) P hP
      have h1 : Polynomial.aeval (Real.pi : ℂ)
          (Polynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) (e P)) =
          MvPolynomial.aeval (fun _ : Fin 1 ↦ (Real.pi : ℂ)) P := by
        rw [Polynomial.aeval_map_algebraMap, MvPolynomial.aeval_def,
          ← MvPolynomial.eval₂_uniqueAlgEquiv (R := algebraicClosure ℚ ℂ) (σ := Fin 1)
            (f := P) (φ := algebraMap (algebraicClosure ℚ ℂ) ℂ)
            (a := fun _ : Fin 1 ↦ (Real.pi : ℂ))]
        rfl
      rw [h1]; exact hp0
    have halg_bar : IsAlgebraic (algebraicClosure ℚ ℂ) (Real.pi : ℂ) :=
      ⟨e P, heP0, by simpa [Polynomial.aeval_map_algebraMap] using hev⟩
    exact hpi_not_alg (halg_bar.restrictScalars ℚ)
  rw [hI0, MvPolynomial.zeroLocus_bot] at hI
  exact hprop.ne hI.symm

/-- Negative witness for `IsBroad`: a singleton $\{0\} \subseteq \mathbb{C}^2$ is not
broad. -/
theorem not_isBroad_singleton_zero :
    ¬ IsBroad ({(0 : Fin 1 ⊕ Fin 1 → ℂ)} : Set (Fin 1 ⊕ Fin 1 → ℂ)) := by
  intro hb
  have h1 := hb.2 1 id strictMono_id
  have himg : projPairCoords (id : Fin 1 → Fin 1) ''
      ({(0 : Fin 1 ⊕ Fin 1 → ℂ)} : Set (Fin 1 ⊕ Fin 1 → ℂ)) = {0} := by
    rw [Set.image_singleton]
    congr 1
    ext (i | i) <;> rfl
  rw [himg, affineDim_def] at h1
  let e : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ ⧸
      MvPolynomial.vanishingIdeal ℂ ({(0 : Fin 1 ⊕ Fin 1 → ℂ)} : Set _) ≃+* ℂ := by
    let ev : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ →+* ℂ :=
      (MvPolynomial.eval (0 : Fin 1 ⊕ Fin 1 → ℂ))
    have hker : RingHom.ker ev =
        MvPolynomial.vanishingIdeal ℂ ({(0 : Fin 1 ⊕ Fin 1 → ℂ)} : Set _) := by
      ext P; simp [RingHom.mem_ker, ev]
    have hsurj : Function.Surjective ev := fun c ↦ ⟨MvPolynomial.C c, by simp [ev]⟩
    exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field] at h1
  exact absurd h1 (by decide)

/-- If $V \subseteq \mathbb{C}^{2n}$ has dominant projection onto the first $n$ coordinates
($\overline{\pi_1(V)}^{\mathrm{Zar}} = \mathbb{C}^n$), then $V$ is broad. -/
theorem isBroad_of_dominant_firstProj {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)}
    (hV : IsAffineVariety V)
    (hdom : MvPolynomial.zariskiClosure ℂ (firstProj '' V) = Set.univ) :
    IsBroad V := by
  refine ⟨hV, fun l idx hidx ↦ ?_⟩
  have hvan_bot : MvPolynomial.vanishingIdeal ℂ (firstProj '' (projPairCoords idx '' V)) = ⊥ := by
    rw [eq_bot_iff]; intro P hP; rw [Ideal.mem_bot]
    have hren_mem : MvPolynomial.rename idx P ∈ MvPolynomial.vanishingIdeal ℂ (firstProj '' V) := by
      rintro _ ⟨p, hpV, rfl⟩
      rw [MvPolynomial.aeval_rename]
      exact hP _ ⟨projPairCoords idx p, ⟨p, hpV, rfl⟩, rfl⟩
    have hvan_V : MvPolynomial.vanishingIdeal ℂ (firstProj '' V) = ⊥ := by
      rw [← MvPolynomial.vanishingIdeal_zariskiClosure, hdom, vanishingIdeal_univ_eq_bot]
    rw [hvan_V, Ideal.mem_bot] at hren_mem
    exact MvPolynomial.rename_injective idx hidx.injective (by rwa [map_zero])
  let I : Ideal (MvPolynomial (Fin l ⊕ Fin l) ℂ) :=
    MvPolynomial.vanishingIdeal ℂ (projPairCoords idx '' V)
  let A := MvPolynomial (Fin l ⊕ Fin l) ℂ ⧸ I
  let inc : MvPolynomial (Fin l) ℂ →ₐ[ℂ] MvPolynomial (Fin l ⊕ Fin l) ℂ :=
    MvPolynomial.rename Sum.inl
  let φ : MvPolynomial (Fin l) ℂ →ₐ[ℂ] A := (Ideal.Quotient.mkₐ ℂ I).comp inc
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro P hP
    have hmemI : inc P ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hP
    have hmem0 : P ∈ MvPolynomial.vanishingIdeal ℂ (firstProj '' (projPairCoords idx '' V)) := by
      rintro _ ⟨q, hq, rfl⟩
      have hq0 := hmemI q hq
      rw [MvPolynomial.aeval_rename] at hq0
      exact hq0
    rwa [hvan_bot, Ideal.mem_bot] at hmem0
  let S : Submonoid A := Submonoid.map φ.toMonoidHom (nonZeroDivisors (MvPolynomial (Fin l) ℂ))
  have hdisj : Disjoint (S : Set A) ((⊥ : Ideal A) : Set A) := by
    rw [Set.disjoint_left]; rintro x ⟨f, hf, rfl⟩ hxbot
    rw [SetLike.mem_coe, Ideal.mem_bot] at hxbot
    exact mem_nonZeroDivisors_iff_ne_zero.mp hf (hφ_inj (by simpa using hxbot))
  obtain ⟨P, hPprime, hPdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S hdisj.symm
  have : P.IsPrime := hPprime
  let ψ : MvPolynomial (Fin l) ℂ →ₐ[ℂ] A ⧸ P := (Ideal.Quotient.mkₐ ℂ P).comp φ
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
    exact Set.disjoint_left.mp hPdisj.2 ((Ideal.Quotient.eq_zero_iff_mem).mp hf)
      ⟨f, mem_nonZeroDivisors_iff_ne_zero.mpr hf0, rfl⟩
  have : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  have hdim_P : ringKrullDim (A ⧸ P) = ((Algebra.trdeg ℂ (A ⧸ P)).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg ℂ (A ⧸ P)
  have htr_poly : Algebra.trdeg ℂ (MvPolynomial (Fin l) ℂ) = (l : Cardinal) := by
    have hdim_poly := TauCeti.ringKrullDim_eq_toNat_trdeg ℂ (MvPolynomial (Fin l) ℂ)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim_poly
    have htoNat : (Algebra.trdeg ℂ (MvPolynomial (Fin l) ℂ)).toNat = l := by
      exact_mod_cast hdim_poly.symm
    have hfin : Algebra.trdeg ℂ (MvPolynomial (Fin l) ℂ) < Cardinal.aleph0 := by
      have : Algebra.IsAlgebraic
          (Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin l → MvPolynomial (Fin l) ℂ)))
          (MvPolynomial (Fin l) ℂ) :=
        ⟨fun x ↦ isAlgebraic_algebraMap
          (⟨x, (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin l)).symm ▸ Algebra.mem_top⟩ :
            Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin l → MvPolynomial (Fin l) ℂ)))⟩
      have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ
        (Set.range (MvPolynomial.X : Fin l → MvPolynomial (Fin l) ℂ))
      have hle' :
          #(Set.range (MvPolynomial.X : Fin l → MvPolynomial (Fin l) ℂ)) ≤ (l : Cardinal) := by
        simpa using
          Cardinal.mk_range_le_lift (f := (MvPolynomial.X : Fin l → MvPolynomial (Fin l) ℂ))
      exact (hle.trans hle').trans_lt Cardinal.natCast_lt_aleph0
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin, htoNat]
  have htr_le : (l : Cardinal) ≤ Algebra.trdeg ℂ (A ⧸ P) :=
    htr_poly ▸ trdeg_le_of_injective ψ hψ_inj
  have htr_fin : Algebra.trdeg ℂ (A ⧸ P) < Cardinal.aleph0 := by
    obtain ⟨Sgen, hSgen⟩ := (inferInstance : Algebra.FiniteType ℂ (A ⧸ P))
    have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Sgen : Set (A ⧸ P))) (A ⧸ P) :=
      ⟨fun x ↦ isAlgebraic_algebraMap
        (⟨x, hSgen.symm ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ (Sgen : Set (A ⧸ P)))⟩
    have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Sgen : Set (A ⧸ P))
    have hfinS : (#(Sgen : Set (A ⧸ P))) < Cardinal.aleph0 :=
      Cardinal.lt_aleph0_of_finite (Sgen : Set (A ⧸ P))
    exact hle.trans_lt hfinS
  have hl_le_toNat : l ≤ (Algebra.trdeg ℂ (A ⧸ P)).toNat := by
    rw [← Nat.cast_le (α := Cardinal), Cardinal.cast_toNat_of_lt_aleph0 htr_fin]
    exact htr_le
  exact (show ((l : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) by
    rw [hdim_P]; exact_mod_cast hl_le_toNat).trans (ringKrullDim_quotient_le P)

/-- If $V \subseteq \mathbb{C}^{2n}$ has dominant projection onto the first $n$ coordinates, then
$V$ is not contained in any nontrivial $\mathbb{Q}$-linear hyperplane
$X_i + a_1 X_j + a_2 = 0$ ($a_1, a_2 \in \mathbb{Q}$). -/
theorem not_subset_ratLinear_of_dominant_firstProj {n : ℕ} {V : Set (Fin n ⊕ Fin n → ℂ)}
    (hdom : MvPolynomial.zariskiClosure ℂ (firstProj '' V) = Set.univ)
    (i j : Fin n) (a₁ a₂ : ℚ) (hnt : i ≠ j ∨ a₁ ≠ -1 ∨ a₂ ≠ 0) :
    ¬ (∀ p ∈ V, p (Sum.inl i) + (a₁ : ℂ) * p (Sum.inl j) + (a₂ : ℂ) = 0) := by
  classical
  intro hall
  let P : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.X i + MvPolynomial.C (a₁ : ℂ) * MvPolynomial.X j + MvPolynomial.C (a₂ : ℂ)
  have hP_van : P ∈ MvPolynomial.vanishingIdeal ℂ (firstProj '' V) := by
    rintro _ ⟨p, hpV, rfl⟩; simpa [P] using hall p hpV
  have hvan : MvPolynomial.vanishingIdeal ℂ (firstProj '' V) = ⊥ := by
    rw [← MvPolynomial.vanishingIdeal_zariskiClosure, hdom, vanishingIdeal_univ_eq_bot]
  rw [hvan, Ideal.mem_bot] at hP_van
  have hev0 : (a₂ : ℂ) = 0 := by
    have h := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℂ))) hP_van
    simpa [P] using h
  have ha₂0 : a₂ = 0 := by exact_mod_cast hev0
  rcases hnt with hij | ha₁ | ha₂
  · have h := congrArg (MvPolynomial.eval (fun k : Fin n ↦ if k = i then (1 : ℂ) else 0)) hP_van
    simp [P, hij.symm, hev0] at h
  · by_cases hij : i = j
    · subst hij
      have h := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ))) hP_van
      simp only [P, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_one,
        map_zero, hev0, add_zero] at h
      exact ha₁ (by exact_mod_cast eq_neg_of_add_eq_zero_right h)
    · have h := congrArg (MvPolynomial.eval (fun k : Fin n ↦ if k = i then (1 : ℂ) else 0)) hP_van
      simp [P, Ne.symm hij, hev0] at h
  · exact ha₂ ha₂0


end Papers.arxiv_2310_01658
