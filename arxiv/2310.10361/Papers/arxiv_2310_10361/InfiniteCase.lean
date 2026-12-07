module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v3, https://arxiv.org/abs/2310.10361v3, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.TensorProduct.Free

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Hypersurfaces Passing Through a Galois Orbit over Infinite Fields

Formalization of the infinite-field case of Asgarli, Ghioca, and Reichstein,
*Linear system of hypersurfaces passing through a Galois orbit* (`arXiv:2310.10361`, Section 2).

Over an infinite field $F$, $m = \binom{n + d}{n}$ points in general position in $\mathbb{P}^n(F)$
impose independent conditions on degree-$d$ homogeneous forms
(`Papers.«arxiv-2310.10361».lem_split_case`).
For any commutative $F$-algebra $E$ of dimension $m$ with basis $b_0, \dots, b_{m-1}$, evaluating
the $m$ degree-$d$ monomials at $a_i = \sum_j y_{i,j} b_j$ and taking the determinant of their
coordinate matrix defines a degree-$md$ homogeneous polynomial $H \in F[y_{i,j}]$ whose vanishing
over any field extension $F'/F$ characterizes the existence of a nonzero degree-$d$ form over
$F'$ vanishing at $a \in (F' \otimes_F E)^{n+1}$
(`Papers.«arxiv-2310.10361».orbitConditionForm`, `Papers.«arxiv-2310.10361».prop_main_infinite`).

For a separable field extension $E/F$ of degree $m$ with normal closure $E^{\mathrm{norm}}$,
Galois group $G = \mathrm{Gal}(E^{\mathrm{norm}}/F)$, and subgroup
$G_0 = \mathrm{Gal}(E^{\mathrm{norm}}/E)$ of index $m$, the universal homogeneous integer
polynomial $P_{d,n} \in \mathbb{Z}[x_{ij}]$ detects whether $m$ points in $\mathbb{P}^n$ lie on a
common degree-$d$ hypersurface, and evaluating $P_{d,n}$ along left-coset representatives
$\sigma_1, \dots, \sigma_m$ of $G_0$ in $G$ gives a nonzero constant multiple of $H(A)$
(`Papers.«arxiv-2310.10361».universalOrbitPoly`,
`Papers.«arxiv-2310.10361».remark_normalClosure_galoisOrbit`).

When $E/F$ is a separable field extension of degree $m$ over an infinite field $F$, choosing a
primitive element and splitting its minimal polynomial over $\overline{F}$ decomposes
$\overline{F} \otimes_F E \simeq_{\overline{F}} \overline{F}^m$ via the Chinese Remainder Theorem,
showing $H \neq 0$ and yielding an $E$-point of $\mathbb{P}^n$ avoiding every nonzero degree-$d$
$F$-hypersurface (`Papers.«arxiv-2310.10361».thm_main_infinite`), together with the equivalent
statement that some tuple $(a_0, \dots, a_n) \in E^{n+1}$ has $F$-linearly independent
degree-$d$ monomials
(`Papers.«arxiv-2310.10361».exists_linearIndependent_monomial_pow_of_infinite`).

Note that `lem_split_case`, `prop_main_infinite`, and `thm_main_infinite` hold for all
$d, n \in \mathbb{N}$ without requiring $d > 0$ or $n > 0$.

## Main declarations

- `Papers.«arxiv-2310.10361».homogeneousMonomialEquivFin`,
  `Papers.«arxiv-2310.10361».finBasisOfFinrankEq`
- `Papers.«arxiv-2310.10361».lem_split_case`
- `Papers.«arxiv-2310.10361».genericCoord`,
  `Papers.«arxiv-2310.10361».orbitMonomialMatrix`,
  `Papers.«arxiv-2310.10361».orbitConditionForm`,
  `Papers.«arxiv-2310.10361».orbitConditionForm_isHomogeneous`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_projectivization`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_of_algEquiv_field`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_pi`,
  `Papers.«arxiv-2310.10361».prop_main_infinite`
- `Papers.«arxiv-2310.10361».universalOrbitMatrix`,
  `Papers.«arxiv-2310.10361».universalOrbitPoly`,
  `Papers.«arxiv-2310.10361».universalOrbitPoly_isHomogeneous`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_eq_zero_iff`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_eq_zero_iff_projectivization`,
  `Papers.«arxiv-2310.10361».index_fixingSubgroup_eq_finrank`,
  `Papers.«arxiv-2310.10361».exists_bijective_leftCoset_reps`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_galoisOrbit_eq`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff_orbitConditionForm`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff`,
  `Papers.«arxiv-2310.10361».remark_normalClosure_galoisOrbit`
- `Papers.«arxiv-2310.10361».thm_main_infinite`,
  `Papers.«arxiv-2310.10361».exists_linearIndependent_monomial_pow_of_infinite`

## Source correspondence

- `hypersurfaces-v8.tex` (Section 2, lines 153–257; Section 1,
  lines 83–89):
- `\label{lem.split-case}`: `Papers.«arxiv-2310.10361».lem_split_case`.
- `\label{prop.main-infinite}`: `Papers.«arxiv-2310.10361».orbitConditionForm`,
  `Papers.«arxiv-2310.10361».orbitConditionForm_isHomogeneous`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_projectivization`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_of_algEquiv_field`,
  `Papers.«arxiv-2310.10361».aeval_orbitConditionForm_eq_zero_iff_pi`,
  `Papers.«arxiv-2310.10361».prop_main_infinite`.
- Section 2 unlabelled `\begin{remark}` (lines 230–239):
  `Papers.«arxiv-2310.10361».universalOrbitPoly`,
  `Papers.«arxiv-2310.10361».universalOrbitPoly_isHomogeneous`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_eq_zero_iff_projectivization`,
  `Papers.«arxiv-2310.10361».index_fixingSubgroup_eq_finrank`,
  `Papers.«arxiv-2310.10361».aeval_universalOrbitPoly_galoisOrbit_eq`,
  `Papers.«arxiv-2310.10361».remark_normalClosure_galoisOrbit`.
- `\label{thm:main}` (infinite-field case, lines 241–257):
  `Papers.«arxiv-2310.10361».thm_main_infinite`.
- Monomial restatement (lines 88–89, infinite-field case):
  `Papers.«arxiv-2310.10361».exists_linearIndependent_monomial_pow_of_infinite`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Combinatorial Indexing of Degree-`d` Monomials and Split General Position -/

section SplitCase

/-- Canonical bijection between `Fin ((n + d).choose n)` and exponent vectors
`s : Fin (n + 1) →₀ ℕ` of total degree `d`. -/
noncomputable def homogeneousMonomialEquivFin (n d : ℕ) :
    Fin ((n + d).choose n) ≃ {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
  let hcard : ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d).card =
      (n + d).choose n := by
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
      Nat.multichoose_eq, show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]
  let eFin : (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d ≃ Fin ((n + d).choose n) :=
    Finset.equivFinOfCardEq hcard
  let eSub : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ≃
      (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d :=
    Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  eFin.symm.trans eSub.symm

/-- Unfolding formula for `Papers.«arxiv-2310.10361».homogeneousMonomialEquivFin`. -/
theorem homogeneousMonomialEquivFin_def (n d : ℕ) :
    homogeneousMonomialEquivFin n d =
      (Finset.equivFinOfCardEq (by
        rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
          Nat.multichoose_eq, show n + 1 + d - 1 = n + d by omega,
          Nat.choose_symm_add])).symm.trans
        (Equiv.subtypeEquiv (Equiv.refl _) (fun s ↦ by
          simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]) :
          {s : Fin (n + 1) →₀ ℕ // s.degree = d} ≃
            (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d).symm :=
  rfl

/-- Every exponent vector produced by `homogeneousMonomialEquivFin n d` has degree `d`. -/
@[simp, grind =]
theorem degree_homogeneousMonomialEquivFin (n d : ℕ) (k : Fin ((n + d).choose n)) :
    (homogeneousMonomialEquivFin n d k).1.degree = d :=
  (homogeneousMonomialEquivFin n d k).2

private lemma finrank_homogeneousSubmodule_fin (F : Type*) [Field F] (n d : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin (n + 1)) F d) = (n + d).choose n := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]

private noncomputable def evalAtProjectivePoint (F : Type*) [Field F] (n d : ℕ)
    (p : Projectivization F (Fin (n + 1) → F)) :
    homogeneousSubmodule (Fin (n + 1)) F d →ₗ[F] F where
  toFun f := eval p.rep f.1
  map_add' f g := by simp
  map_smul' c f := by simp

private lemma iInf_ker_snoc {α V F : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k : ℕ} (P : Fin k → α) (pNext : α) (L : α → V →ₗ[F] F) :
    (⨅ i : Fin (k + 1), LinearMap.ker (L (Fin.snoc (α := fun _ ↦ α) P pNext i))) =
      (⨅ i : Fin k, LinearMap.ker (L (P i))) ⊓ LinearMap.ker (L pNext) := by
  let S : Fin (k + 1) → Submodule F V :=
    fun i ↦ LinearMap.ker (L (Fin.snoc (α := fun _ ↦ α) P pNext i))
  refine le_antisymm ?_ ?_
  · refine le_inf (le_iInf fun i ↦ ?_) ?_
    · have hi := iInf_le S i.castSucc
      simpa only [S, Fin.snoc_castSucc] using hi
    · have hl := iInf_le S (Fin.last k)
      simpa only [S, Fin.snoc_last] using hl
  · refine le_iInf fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [S, Fin.snoc_last] using (inf_le_right : _ ⊓ LinearMap.ker (L pNext) ≤ _)
    · simpa only [S, Fin.snoc_castSucc] using
        (inf_le_left.trans (iInf_le (fun j ↦ LinearMap.ker (L (P j))) j))

private lemma finsupp_eq_zero_of_degree_eq_zero {n : ℕ} {s : Fin (n + 1) →₀ ℕ}
    (hs : s.degree = 0) : s = 0 := by
  rw [Finsupp.degree_eq_sum, Finset.sum_eq_zero_iff] at hs
  exact Finsupp.ext fun i ↦ hs i (Finset.mem_univ i)

private lemma aeval_eq_algebraMap_coeff_zero_of_isHomogeneous_zero
    {F S : Type*} [Field F] [CommRing S] [Algebra F S] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous 0) (v : Fin (n + 1) → S) :
    MvPolynomial.aeval v f = algebraMap F S (f.coeff 0) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Finset.sum_eq_single (0 : Fin (n + 1) →₀ ℕ)]
  · simp
  · intro s hs hne
    have hdeg : s.degree ≠ 0 := fun hd ↦ hne (finsupp_eq_zero_of_degree_eq_zero hd)
    have hzero : f.coeff s = 0 := hf.coeff_eq_zero hdeg
    simp [hzero]
  · intro h0
    simp [notMem_support_iff.mp h0]

/-- Over an infinite field `F`, for any `d, n : ℕ` and `m = (n + d).choose n`,
there exist `m` points in `ℙ^n(F)` not simultaneously lying on any nonzero degree-`d`
hypersurface defined over `F`. -/
theorem lem_split_case {F : Type*} [Field F] [Infinite F] {d n : ℕ} :
    ∃ P : Fin ((n + d).choose n) → Projectivization F (Fin (n + 1) → F),
      ∀ f : MvPolynomial (Fin (n + 1)) F,
        f.IsHomogeneous d → f ≠ 0 → ∃ k : Fin ((n + d).choose n), P k ∉ f.projectiveZeroSet F := by
  classical
  let m := (n + d).choose n
  let V := homogeneousSubmodule (Fin (n + 1)) F d
  have hVfin : Module.finrank F V = m := finrank_homogeneousSubmodule_fin F n d
  have hv0_std : Pi.single (M := fun _ ↦ F) (0 : Fin (n + 1)) (1 : F) ≠ 0 := by
    intro h0
    simpa using congrFun h0 0
  have hclaim : ∀ k : ℕ, k ≤ m →
      ∃ P : Fin k → Projectivization F (Fin (n + 1) → F),
        Module.finrank F ↥(⨅ i : Fin k, LinearMap.ker (evalAtProjectivePoint F n d (P i))) ≤
          m - k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      rw [iInf_of_isEmpty, sInf_empty, finrank_top, hVfin, Nat.sub_zero]
    | succ k ih =>
      obtain ⟨P, hP⟩ := ih (Nat.le_of_succ_le hk)
      set W : Submodule F V := ⨅ i : Fin k, LinearMap.ker (evalAtProjectivePoint F n d (P i))
      have hW_le : Module.finrank F W ≤ m - k := hP
      by_cases hW0 : Module.finrank F W = 0
      · let pNext := Projectivization.mk F (Pi.single (M := fun _ ↦ F) 0 (1 : F)) hv0_std
        refine ⟨Fin.snoc P pNext, ?_⟩
        rw [iInf_ker_snoc P pNext (evalAtProjectivePoint F n d)]
        change Module.finrank F ↥(W ⊓ LinearMap.ker (evalAtProjectivePoint F n d pNext)) ≤
          m - (k + 1)
        have hle := Submodule.finrank_mono (inf_le_left :
          W ⊓ LinearMap.ker (evalAtProjectivePoint F n d pNext) ≤ W)
        omega
      · have hWne : W ≠ ⊥ := fun hbot ↦ hW0 (by rw [hbot, finrank_bot])
        obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        have hfne : (f : MvPolynomial (Fin (n + 1)) F) ≠ 0 := fun h0 ↦
          hf0 (Subtype.ext h0)
        have hfh : (f : MvPolynomial (Fin (n + 1)) F).IsHomogeneous d :=
          (mem_homogeneousSubmodule d _).mp f.2
        obtain ⟨v, hv, hv_eval⟩ :
            ∃ (v : Fin (n + 1) → F) (_ : v ≠ 0),
              eval v (f : MvPolynomial (Fin (n + 1)) F) ≠ 0 := by
          by_cases hd0 : d = 0
          · subst hd0
            refine ⟨Pi.single (M := fun _ ↦ F) 0 (1 : F), hv0_std, ?_⟩
            rw [← MvPolynomial.aeval_eq_eval,
              aeval_eq_algebraMap_coeff_zero_of_isHomogeneous_zero hfh]
            simp only [Algebra.algebraMap_self, RingHom.id_apply]
            intro hc0
            apply hfne
            ext s
            by_cases hs : s = 0
            · simpa [hs] using hc0
            · have hdeg : s.degree ≠ 0 := fun h ↦ hs (finsupp_eq_zero_of_degree_eq_zero h)
              simpa using hfh.coeff_eq_zero hdeg
          · have hne_all :
                ¬ ∀ v : Fin (n + 1) → F, eval v (f : MvPolynomial (Fin (n + 1)) F) = 0 := by
              intro hall
              exact hfne (MvPolynomial.funext fun v ↦ by simpa using hall v)
            push Not at hne_all
            obtain ⟨v, hv_eval⟩ := hne_all
            have hv : v ≠ 0 := by
              rintro rfl
              have h0 := hfh.eval_smul (0 : F) (0 : Fin (n + 1) → F)
              rw [zero_smul, zero_pow hd0, zero_mul] at h0
              exact hv_eval h0
            exact ⟨v, hv, hv_eval⟩
        let pNext := Projectivization.mk F v hv
        have hp_not_zero : pNext ∉ (f : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet F := by
          rw [hfh.mem_projectiveZeroSet_mk_iff hv]
          simpa using hv_eval
        have hf_not_ker : f ∉ LinearMap.ker (evalAtProjectivePoint F n d pNext) := by
          intro hker
          apply hp_not_zero
          rw [hfh.mem_projectiveZeroSet_iff_aeval_rep]
          simpa [evalAtProjectivePoint] using hker
        have hlt : W ⊓ LinearMap.ker (evalAtProjectivePoint F n d pNext) < W :=
          lt_of_le_of_ne inf_le_left fun hEq ↦ hf_not_ker (hEq ▸ hfW).2
        have hfin_lt : Module.finrank F ↥(W ⊓ LinearMap.ker (evalAtProjectivePoint F n d pNext)) <
            Module.finrank F W := Submodule.finrank_lt_finrank_of_lt hlt
        refine ⟨Fin.snoc P pNext, ?_⟩
        rw [iInf_ker_snoc P pNext (evalAtProjectivePoint F n d)]
        change Module.finrank F ↥(W ⊓ LinearMap.ker (evalAtProjectivePoint F n d pNext)) ≤
          m - (k + 1)
        omega
  obtain ⟨P, hP⟩ := hclaim m le_rfl
  rw [Nat.sub_self, Nat.le_zero, Submodule.finrank_eq_zero] at hP
  refine ⟨P, fun f hf hf0 ↦ ?_⟩
  let fV : V := ⟨f, (mem_homogeneousSubmodule d f).mpr hf⟩
  have hfV0 : fV ≠ 0 := fun h0 ↦ hf0 (congrArg Subtype.val h0)
  have hfV_notMem : fV ∉ (⨅ i : Fin m, LinearMap.ker (evalAtProjectivePoint F n d (P i))) := by
    rw [hP]
    exact fun hmem ↦ hfV0 (by simpa using hmem)
  rw [Submodule.mem_iInf] at hfV_notMem
  push Not at hfV_notMem
  obtain ⟨k, hk⟩ := hfV_notMem
  refine ⟨k, fun hzero ↦ hk ?_⟩
  rw [hf.mem_projectiveZeroSet_iff_aeval_rep] at hzero
  simpa [evalAtProjectivePoint, fV] using hzero

end SplitCase

/-! ### 2. The Determinantal Condition Polynomial Over Any Commutative Algebra -/

section OrbitConditionForm

/-- Construct a `Fin m`-indexed `F`-basis of a commutative `F`-algebra `E` from
`Module.finrank F E = m` when `0 < m`. -/
noncomputable def finBasisOfFinrankEq {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) : Module.Basis (Fin m) F E :=
  have : Module.Finite F E := Module.finite_of_finrank_pos (hm ▸ hm0)
  (Module.finBasis F E).reindex (finCongr hm)

/-- Unfolding formula for `Papers.«arxiv-2310.10361».finBasisOfFinrankEq`. -/
theorem finBasisOfFinrankEq_def {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (hm0 : 0 < m) (hm : Module.finrank F E = m) :
    finBasisOfFinrankEq hm0 hm =
      let : Module.Finite F E := Module.finite_of_finrank_pos (hm ▸ hm0)
      (Module.finBasis F E).reindex (finCongr hm) :=
  rfl

/-- Generic coordinate vector `∑ j, X (i, j) ⊗ₜ b j` in
`MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F ⊗[F] E`. -/
noncomputable def genericCoord {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F ⊗[F] E :=
  ∑ j, (X (i, j) : MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F) ⊗ₜ[F] b j

/-- Unfolding formula for `Papers.«arxiv-2310.10361».genericCoord`. -/
theorem genericCoord_def {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) (i : Fin (n + 1)) :
    genericCoord n d b i =
      ∑ j, (X (i, j) : MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F) ⊗ₜ[F] b j :=
  rfl

/-- The `m × m` matrix whose `(k, t)` entry is the `b t`-coordinate of the `k`-th degree-`d`
monomial evaluated at `genericCoord n d b`. -/
noncomputable def orbitMonomialMatrix {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) :
    Matrix (Fin ((n + d).choose n)) (Fin ((n + d).choose n))
      (MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F) :=
  let R := MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F
  Matrix.of fun k t ↦
    (Algebra.TensorProduct.basis R b).repr
      (∏ i : Fin (n + 1), genericCoord n d b i ^ ((homogeneousMonomialEquivFin n d k).1 i)) t

/-- Unfolding formula for `Papers.«arxiv-2310.10361».orbitMonomialMatrix`. -/
theorem orbitMonomialMatrix_def {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) :
    orbitMonomialMatrix n d b =
      let R := MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F
      Matrix.of fun k t ↦
        (Algebra.TensorProduct.basis R b).repr
          (∏ i : Fin (n + 1),
            genericCoord n d b i ^ ((homogeneousMonomialEquivFin n d k).1 i)) t :=
  rfl

/-- Evaluation of `orbitMonomialMatrix n d b` at `(k, t)`. -/
@[simp, grind =]
theorem orbitMonomialMatrix_apply {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (k t : Fin ((n + d).choose n)) :
    orbitMonomialMatrix n d b k t =
      (Algebra.TensorProduct.basis (MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F) b).repr
        (∏ i : Fin (n + 1),
          genericCoord n d b i ^ ((homogeneousMonomialEquivFin n d k).1 i)) t :=
  rfl

/-- The determinantal polynomial `H ∈ F[y_{i,j}]` characterizing when a point of
`(F' ⊗[F] E)^{n+1}` lies on a degree-`d` hypersurface over `F'`. -/
noncomputable def orbitConditionForm {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) :
    MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F :=
  (orbitMonomialMatrix n d b).det

/-- Unfolding formula for `Papers.«arxiv-2310.10361».orbitConditionForm`. -/
theorem orbitConditionForm_def {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) :
    orbitConditionForm n d b = (orbitMonomialMatrix n d b).det :=
  rfl

private def IsHomogeneousTensor {σ F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) (r : ℕ)
    (z : MvPolynomial σ F ⊗[F] E) : Prop :=
  ∀ t : Fin m,
    ((Algebra.TensorProduct.basis (MvPolynomial σ F) b).repr z t).IsHomogeneous r

private lemma isHomogeneousTensor_one {σ F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) :
    IsHomogeneousTensor b 0 (1 : MvPolynomial σ F ⊗[F] E) := by
  intro t
  have h1 : (1 : MvPolynomial σ F ⊗[F] E) = (1 : MvPolynomial σ F) ⊗ₜ[F] (1 : E) := rfl
  rw [h1, Algebra.TensorProduct.basis_repr_tmul]
  simpa [Finsupp.mapRange_apply, algebraMap_eq] using isHomogeneous_C σ (b.repr 1 t)

private lemma isHomogeneousTensor_one_tmul {σ F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) (e : E) :
    IsHomogeneousTensor b 0 ((1 : MvPolynomial σ F) ⊗ₜ[F] e) := by
  intro t
  rw [Algebra.TensorProduct.basis_repr_tmul]
  simpa [Finsupp.mapRange_apply, algebraMap_eq] using isHomogeneous_C σ (b.repr e t)

private lemma isHomogeneousTensor_mul {σ F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) {r₁ r₂ : ℕ}
    {z₁ z₂ : MvPolynomial σ F ⊗[F] E}
    (hz₁ : IsHomogeneousTensor b r₁ z₁) (hz₂ : IsHomogeneousTensor b r₂ z₂) :
    IsHomogeneousTensor b (r₁ + r₂) (z₁ * z₂) := by
  let R := MvPolynomial σ F
  let B := Algebra.TensorProduct.basis R b
  have hz₁_eq : z₁ = ∑ u, (B.repr z₁ u) ⊗ₜ[F] b u := by
    conv_lhs => rw [← B.sum_repr z₁]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Algebra.TensorProduct.basis_apply, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hz₂_eq : z₂ = ∑ v, (B.repr z₂ v) ⊗ₜ[F] b v := by
    conv_lhs => rw [← B.sum_repr z₂]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Algebra.TensorProduct.basis_apply, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  intro t
  have hmul : z₁ * z₂ =
      ∑ u : Fin m, ∑ v : Fin m, ((B.repr z₁ u * B.repr z₂ v) • ((1 : R) ⊗ₜ[F] (b u * b v))) := by
    conv_lhs => rw [hz₁_eq, hz₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← B.coord_apply, hmul]
  simp_rw [map_sum, map_smul, smul_eq_mul, B.coord_apply]
  refine IsHomogeneous.sum Finset.univ _ (r₁ + r₂) fun u _ ↦
    IsHomogeneous.sum Finset.univ _ (r₁ + r₂) fun v _ ↦ ?_
  exact ((hz₁ u).mul (hz₂ v)).mul (isHomogeneousTensor_one_tmul b (b u * b v) t)

private lemma isHomogeneousTensor_pow {σ F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) {r : ℕ} {z : MvPolynomial σ F ⊗[F] E}
    (hz : IsHomogeneousTensor b r z) (k : ℕ) :
    IsHomogeneousTensor b (k * r) (z ^ k) := by
  induction k with
  | zero => simpa using isHomogeneousTensor_one b
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomogeneousTensor_mul b ih hz

private lemma isHomogeneousTensor_prod {σ ι F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) (s : Finset ι)
    (g : ι → ℕ) (f : ι → MvPolynomial σ F ⊗[F] E)
    (hf : ∀ i ∈ s, IsHomogeneousTensor b (g i) (f i)) :
    IsHomogeneousTensor b (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousTensor_one b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isHomogeneousTensor_mul b (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHomogeneousTensor_genericCoord {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) (i : Fin (n + 1)) :
    IsHomogeneousTensor b 1 (genericCoord n d b i) := by
  intro t
  let R := MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F
  let B := Algebra.TensorProduct.basis R b
  rw [← B.coord_apply, genericCoord_def, map_sum]
  refine IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦ ?_
  rw [B.coord_apply, Algebra.TensorProduct.basis_repr_tmul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.mapRange_apply, algebraMap_eq]
  simpa using (isHomogeneous_X F (i, j)).mul (isHomogeneous_C _ (b.repr (b j) t))

private lemma orbitMonomialMatrix_isHomogeneous {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (k t : Fin ((n + d).choose n)) :
    (orbitMonomialMatrix n d b k t).IsHomogeneous d := by
  have hprod := isHomogeneousTensor_prod b Finset.univ
    (fun i ↦ (homogeneousMonomialEquivFin n d k).1 i)
    (fun i ↦ genericCoord n d b i ^ ((homogeneousMonomialEquivFin n d k).1 i))
    fun i _ ↦ by
      simpa [mul_one] using isHomogeneousTensor_pow b (isHomogeneousTensor_genericCoord n d b i) _
  have hdeg : (∑ i : Fin (n + 1), (homogeneousMonomialEquivFin n d k).1 i) = d := by
    rw [← Finsupp.degree_eq_sum]
    exact degree_homogeneousMonomialEquivFin n d k
  simpa [orbitMonomialMatrix_apply, hdeg] using hprod t

/-- The determinantal polynomial `orbitConditionForm n d b` is homogeneous of degree
`((n + d).choose n) * d`. -/
theorem orbitConditionForm_isHomogeneous {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (n d : ℕ) (b : Module.Basis (Fin ((n + d).choose n)) F E) :
    (orbitConditionForm n d b).IsHomogeneous ((n + d).choose n * d) := by
  rw [orbitConditionForm_def, Matrix.det_apply']
  refine IsHomogeneous.sum Finset.univ _ ((n + d).choose n * d) fun σ _ ↦ ?_
  have hprod : (∏ x : Fin ((n + d).choose n), orbitMonomialMatrix n d b (σ x) x).IsHomogeneous
      ((n + d).choose n * d) := by
    have hsum : (∑ _x : Fin ((n + d).choose n), d) = (n + d).choose n * d := by
      simp
    rw [← hsum]
    refine IsHomogeneous.prod Finset.univ _ (fun _ ↦ d) fun x _ ↦
      orbitMonomialMatrix_isHomogeneous n d b (σ x) x
  simpa [Units.smul_def, zsmul_eq_mul] using
    (isHomogeneous_C _ ((Equiv.Perm.sign σ : ℤ) : F)).mul hprod

private lemma aeval_orbitMonomialMatrix_apply {F E F' : Type*} [Field F] [CommRing E] [Algebra F E]
    [Field F'] [Algebra F F'] (n d : ℕ)
    (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (a : Fin (n + 1) → F' ⊗[F] E)
    (y : Fin (n + 1) × Fin ((n + d).choose n) → F')
    (ha : ∀ i, a i = ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j))
    (k t : Fin ((n + d).choose n)) :
    MvPolynomial.aeval y (orbitMonomialMatrix n d b k t) =
      (Algebra.TensorProduct.basis F' b).repr
        (∏ i : Fin (n + 1), a i ^ ((homogeneousMonomialEquivFin n d k).1 i)) t := by
  let R := MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F
  let B := Algebra.TensorProduct.basis R b
  let B' := Algebra.TensorProduct.basis F' b
  let φ : R ⊗[F] E →ₐ[F] F' ⊗[F] E :=
    Algebra.TensorProduct.map (MvPolynomial.aeval y) (AlgHom.id F E)
  let z : R ⊗[F] E :=
    ∏ i : Fin (n + 1), genericCoord n d b i ^ ((homogeneousMonomialEquivFin n d k).1 i)
  have hφ_coord (i : Fin (n + 1)) : φ (genericCoord n d b i) = a i := by
    rw [genericCoord_def, map_sum, ha i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, aeval_X,
      _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hφ_z : φ z = ∏ i : Fin (n + 1), a i ^ ((homogeneousMonomialEquivFin n d k).1 i) := by
    simp [z, map_prod, map_pow, hφ_coord]
  have hz_eq : z = ∑ u, (B.repr z u) ⊗ₜ[F] b u := by
    conv_lhs => rw [← B.sum_repr z]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Algebra.TensorProduct.basis_apply, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hφ_z_repr : φ z = ∑ u, MvPolynomial.aeval y (B.repr z u) • ((1 : F') ⊗ₜ[F] b u) := by
    conv_lhs => rw [hz_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hB' : ∀ u, B'.repr ((1 : F') ⊗ₜ[F] b u) t = if u = t then 1 else 0 := fun u ↦ by
    rw [← Algebra.TensorProduct.basis_apply (A := F') b u]
    change B'.repr (B' u) t = _
    rw [B'.repr_self, Finsupp.single_apply, eq_comm]
  rw [← hφ_z, ← B'.coord_apply, hφ_z_repr, map_sum]
  have hsum_eq :
      (∑ u, B'.coord t (MvPolynomial.aeval y (B.repr z u) • ((1 : F') ⊗ₜ[F] b u))) =
        ∑ u, if u = t then MvPolynomial.aeval y (B.repr z u) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, smul_eq_mul, B'.coord_apply, hB' u, mul_ite, mul_one, mul_zero]
  rw [hsum_eq, Finset.sum_ite_eq' Finset.univ t]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- Over any field extension `F'/F`, `MvPolynomial.aeval y (orbitConditionForm n d b) = 0` holds
if and only if there is a nonzero homogeneous degree-`d` polynomial `f ∈ F'[X_0, …, X_n]`
vanishing at `a`. -/
theorem aeval_orbitConditionForm_eq_zero_iff {F E F' : Type*} [Field F] [CommRing E] [Algebra F E]
    [Field F'] [Algebra F F'] {n d : ℕ}
    (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (a : Fin (n + 1) → F' ⊗[F] E)
    (y : Fin (n + 1) × Fin ((n + d).choose n) → F')
    (ha : ∀ i, a i = ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j)) :
    MvPolynomial.aeval y (orbitConditionForm n d b) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) F',
        f.IsHomogeneous d ∧ f ≠ 0 ∧ MvPolynomial.aeval a f = 0 := by
  let m := (n + d).choose n
  let B' := Algebra.TensorProduct.basis F' b
  let v : Fin m → F' ⊗[F] E := fun k ↦
    ∏ i : Fin (n + 1), a i ^ ((homogeneousMonomialEquivFin n d k).1 i)
  have hdet : MvPolynomial.aeval y (orbitConditionForm n d b) = B'.det v := by
    rw [orbitConditionForm_def, AlgHom.map_det, B'.det_apply, ← Matrix.det_transpose]
    congr 1
    ext k t
    rw [Matrix.transpose_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.toMatrix_apply]
    exact aeval_orbitMonomialMatrix_apply n d b a y ha t k
  have : FiniteDimensional F' (F' ⊗[F] E) := Module.Finite.of_basis B'
  have hfin : Module.finrank F' (F' ⊗[F] E) = m := by
    rw [Module.finrank_eq_card_basis B', Fintype.card_fin]
  have hdet_zero : B'.det v = 0 ↔ ¬ LinearIndependent F' v := by
    rw [← not_iff_not, not_not, ← ne_eq, ← isUnit_iff_ne_zero, ← B'.is_basis_iff_det]
    refine ⟨fun ⟨hli, _⟩ ↦ hli, fun hli ↦
      ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp [hfin])⟩⟩
  rw [hdet, hdet_zero, Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨c, hc0, k₀, hk₀⟩
    refine ⟨∑ k : Fin m, c k • monomial (homogeneousMonomialEquivFin n d k).1 (1 : F'),
      ?_, ?_, ?_⟩
    · refine IsHomogeneous.sum Finset.univ _ d fun k _ ↦ ?_
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C _ (c k)).mul
        (isHomogeneous_monomial _ (degree_homogeneousMonomialEquivFin n d k))
    · intro hzero
      apply hk₀
      have hcoeff := congrArg (fun p : MvPolynomial (Fin (n + 1)) F' ↦
        p.coeff (homogeneousMonomialEquivFin n d k₀).1) hzero
      simp only [coeff_sum] at hcoeff
      rw [Finset.sum_eq_single k₀] at hcoeff
      · simpa using hcoeff
      · intro k _ hk
        have hne : (homogeneousMonomialEquivFin n d k).1 ≠
            (homogeneousMonomialEquivFin n d k₀).1 :=
          fun h ↦ hk ((homogeneousMonomialEquivFin n d).injective (Subtype.ext h))
        simp [coeff_monomial, hne]
      · simp
    · rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hc0
      rw [map_smul, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  · rintro ⟨f, hfh, hf0, haf⟩
    let bMon := (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := F') d).reindex
      (homogeneousMonomialEquivFin n d).symm
    let fSub : homogeneousSubmodule (Fin (n + 1)) F' d :=
      ⟨f, (mem_homogeneousSubmodule d f).mpr hfh⟩
    let c : Fin m → F' := fun k ↦ bMon.repr fSub k
    have hf_eq :
        f = ∑ k : Fin m, c k • monomial (homogeneousMonomialEquivFin n d k).1 (1 : F') := by
      have hsum := congrArg Subtype.val (bMon.sum_repr fSub)
      simpa [bMon, fSub, c, Submodule.coe_sum] using hsum.symm
    refine ⟨c, ?_, ?_⟩
    · rw [← haf, hf_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    · by_contra hc0
      push Not at hc0
      apply hf0
      rw [hf_eq]
      simp [hc0]

/-- Projective specialization of `aeval_orbitConditionForm_eq_zero_iff` along an `F'`-algebra
isomorphism `e : F' ⊗[F] E ≃ₐ[F'] K` onto a field `K`. -/
theorem aeval_orbitConditionForm_eq_zero_iff_of_algEquiv_field {F E F' K : Type*}
    [Field F] [CommRing E] [Algebra F E] [Field F'] [Algebra F F']
    [Field K] [Algebra F' K] {n d : ℕ}
    (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (e : F' ⊗[F] E ≃ₐ[F'] K)
    (P : Projectivization K (Fin (n + 1) → K))
    (y : Fin (n + 1) × Fin ((n + d).choose n) → F')
    (hP : ∀ i, P.rep i = ∑ j, y (i, j) • e ((1 : F') ⊗ₜ[F] b j)) :
    MvPolynomial.aeval y (orbitConditionForm n d b) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) F',
        f.IsHomogeneous d ∧ f ≠ 0 ∧ P ∈ f.projectiveZeroSet K := by
  let a : Fin (n + 1) → F' ⊗[F] E := fun i ↦ ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j)
  have hea : ∀ i, e (a i) = P.rep i := fun i ↦ by
    simp [a, hP, map_sum, map_smul]
  rw [aeval_orbitConditionForm_eq_zero_iff b a y (fun _ ↦ rfl)]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ and_congr_right fun _ ↦ ?_
  have ha_eq : MvPolynomial.aeval a f = 0 ↔ MvPolynomial.aeval P.rep f = 0 := by
    rw [← e.injective.eq_iff, map_zero, ← AlgEquiv.coe_toAlgHom e, comp_aeval_apply a e.toAlgHom f]
    simp [hea]
  exact ha_eq.trans (hf.mem_projectiveZeroSet_iff_aeval_rep P).symm

/-- Projective specialization of `aeval_orbitConditionForm_eq_zero_iff` when `F' ⊗[F] E` is a
field (`IsField (F' ⊗[F] E)`). -/
theorem aeval_orbitConditionForm_eq_zero_iff_projectivization {F E F' : Type*}
    [Field F] [CommRing E] [Algebra F E] [Field F'] [Algebra F F'] {n d : ℕ}
    (b : Module.Basis (Fin ((n + d).choose n)) F E) (hfield : IsField (F' ⊗[F] E)) :
    let _ : Field (F' ⊗[F] E) := hfield.toField
    ∀ (P : Projectivization (F' ⊗[F] E) (Fin (n + 1) → F' ⊗[F] E))
      (y : Fin (n + 1) × Fin ((n + d).choose n) → F'),
      (∀ i, P.rep i = ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j)) →
      (MvPolynomial.aeval y (orbitConditionForm n d b) = 0 ↔
        ∃ f : MvPolynomial (Fin (n + 1)) F',
          f.IsHomogeneous d ∧ f ≠ 0 ∧ P ∈ f.projectiveZeroSet (F' ⊗[F] E)) := by
  intro _ P y hP
  exact aeval_orbitConditionForm_eq_zero_iff_of_algEquiv_field b AlgEquiv.refl P y hP

/-- Split-algebra specialization of `aeval_orbitConditionForm_eq_zero_iff` when
`e : F' ⊗[F] E ≃ₐ[F'] (Fin m → F')`: vanishing of `orbitConditionForm n d b` on the coordinates of
`e.symm (fun k ↦ (P k).rep i)` detects when `P : Fin m → ℙ^n(F')` lies on a degree-`d`
hypersurface over `F'`. -/
theorem aeval_orbitConditionForm_eq_zero_iff_pi {F E F' : Type*}
    [Field F] [CommRing E] [Algebra F E] [Field F'] [Algebra F F'] {n d : ℕ}
    (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (e : F' ⊗[F] E ≃ₐ[F'] (Fin ((n + d).choose n) → F'))
    (P : Fin ((n + d).choose n) → Projectivization F' (Fin (n + 1) → F')) :
    MvPolynomial.aeval (fun p : Fin (n + 1) × Fin ((n + d).choose n) ↦
        (Algebra.TensorProduct.basis F' b).repr (e.symm fun k ↦ (P k).rep p.1) p.2)
      (orbitConditionForm n d b) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) F',
        f.IsHomogeneous d ∧ f ≠ 0 ∧
          ∀ k : Fin ((n + d).choose n), P k ∈ f.projectiveZeroSet F' := by
  let B' := Algebra.TensorProduct.basis F' b
  let a : Fin (n + 1) → F' ⊗[F] E := fun i ↦ e.symm (fun k ↦ (P k).rep i)
  let y : Fin (n + 1) × Fin ((n + d).choose n) → F' := fun p ↦ B'.repr (a p.1) p.2
  have ha : ∀ i, a i = ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j) := fun i ↦ by
    conv_lhs => rw [← B'.sum_repr (a i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.TensorProduct.basis_apply]
  rw [aeval_orbitConditionForm_eq_zero_iff b a y ha]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ and_congr_right fun _ ↦ ?_
  have he : MvPolynomial.aeval a f = 0 ↔ ∀ k, MvPolynomial.aeval (P k).rep f = 0 := by
    rw [← e.injective.eq_iff, map_zero, _root_.funext_iff]
    refine forall_congr' fun k ↦ ?_
    let ψ : F' ⊗[F] E →ₐ[F'] F' := (Pi.evalAlgHom F' (fun _ ↦ F') k).comp e.toAlgHom
    have hcomp := comp_aeval_apply a ψ f
    change ψ (MvPolynomial.aeval a f) = 0 ↔ _
    rw [hcomp]
    simp [ψ, a]
  refine he.trans (forall_congr' fun k ↦ ?_)
  exact (hf.mem_projectiveZeroSet_iff_aeval_rep (P k)).symm

/-- For any `d, n : ℕ`, given any commutative `F`-algebra `E` of dimension
`m = (n + d).choose n`, there exist an `F`-basis `b` of `E` and a degree-`m * d` homogeneous
polynomial `H` over `F` whose vanishing characterizes, over every field extension `F'/F`, whether a
point of `(F' ⊗[F] E)^{n+1}` satisfies a nonzero degree-`d` homogeneous equation over `F'`. -/
theorem prop_main_infinite.{u, v, w} {F : Type u} [Field F] {E : Type v} [CommRing E]
    [Algebra F E] {d n : ℕ} (hm : Module.finrank F E = (n + d).choose n) :
    ∃ (b : Module.Basis (Fin ((n + d).choose n)) F E)
      (H : MvPolynomial (Fin (n + 1) × Fin ((n + d).choose n)) F),
      H.IsHomogeneous ((n + d).choose n * d) ∧
      ∀ (F' : Type w) [Field F'] [Algebra F F'],
        ∀ (a : Fin (n + 1) → F' ⊗[F] E)
          (y : Fin (n + 1) × Fin ((n + d).choose n) → F'),
          (∀ i, a i = ∑ j, y (i, j) • ((1 : F') ⊗ₜ[F] b j)) →
            (MvPolynomial.aeval y H = 0 ↔
              ∃ f : MvPolynomial (Fin (n + 1)) F',
                f.IsHomogeneous d ∧ f ≠ 0 ∧ MvPolynomial.aeval a f = 0) := by
  have hm0 : 0 < (n + d).choose n := Nat.choose_pos (Nat.le_add_right n d)
  let b := finBasisOfFinrankEq hm0 hm
  refine ⟨b, orbitConditionForm n d b, orbitConditionForm_isHomogeneous n d b, ?_⟩
  intro F' _ _ a y ha
  exact aeval_orbitConditionForm_eq_zero_iff b a y ha

end OrbitConditionForm

/-! ### 3. Main Theorem Over Infinite Fields and Monomial Restatement -/

section MainInfinite

private noncomputable def tensorAdjoinRootEquivQuotient {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] (p : Polynomial F) :
    F' ⊗[F] AdjoinRoot p ≃ₐ[F']
      Polynomial F' ⧸ Ideal.span {p.map (algebraMap F F')} := by
  let I : Ideal (Polynomial F') := Ideal.span {p.map (algebraMap F F')}
  let Q := Polynomial F' ⧸ I
  let ι : F →ₐ[F] Q := ((Algebra.ofId F' Q).restrictScalars F).comp (Algebra.ofId F F')
  let π : Polynomial F' →ₐ[F'] Q := Ideal.Quotient.mkₐ F' I
  have hq : Polynomial.eval₂ ι (Ideal.Quotient.mk I Polynomial.X) p = 0 := by
    have hcomp : ι.toRingHom = (algebraMap F' Q).comp (algebraMap F F') := rfl
    rw [← AlgHom.toRingHom_eq_coe, hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    have hpi : π (p.map (algebraMap F F')) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hcomp_pi := Polynomial.aeval_algHom_apply π Polynomial.X (p.map (algebraMap F F'))
    rw [Polynomial.aeval_X_left_apply] at hcomp_pi
    change Polynomial.aeval (π Polynomial.X) (p.map (algebraMap F F')) = 0
    exact hcomp_pi.trans hpi
  let fwd : F' ⊗[F] AdjoinRoot p →ₐ[F'] Q :=
    Algebra.TensorProduct.lift (Algebra.ofId F' Q)
      (AdjoinRoot.liftAlgHom p ι _ hq) fun _ _ ↦ .all ..
  have hinv_ker : Polynomial.aeval ((1 : F') ⊗ₜ[F] AdjoinRoot.root p)
      (p.map (algebraMap F F')) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply]
    have hcomp := Polynomial.aeval_algHom_apply
      (Algebra.TensorProduct.includeRight : AdjoinRoot p →ₐ[F] F' ⊗[F] AdjoinRoot p)
      (AdjoinRoot.root p) p
    rw [hcomp]
    have hroot : Polynomial.aeval (AdjoinRoot.root p) p = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hroot, map_zero]
  let bwd : Q →ₐ[F'] F' ⊗[F] AdjoinRoot p :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval ((1 : F') ⊗ₜ[F] AdjoinRoot.root p)) fun g hg ↦ by
      rw [Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      rw [map_mul, hinv_ker, zero_mul]
  have hbwd_mk : ∀ g : Polynomial F',
      bwd (Ideal.Quotient.mk I g) = Polynomial.aeval ((1 : F') ⊗ₜ[F] AdjoinRoot.root p) g :=
    fun _ ↦ rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    ext1
    change fwd (bwd (Ideal.Quotient.mk I Polynomial.X)) = Ideal.Quotient.mk I Polynomial.X
    rw [hbwd_mk, Polynomial.aeval_X]
    simp [fwd, AdjoinRoot.liftAlgHom_root]
  · refine Algebra.TensorProduct.ext ?_ ?_
    · ext
    · apply AdjoinRoot.algHom_ext
      change bwd (fwd (1 ⊗ₜ[F] AdjoinRoot.root p)) = 1 ⊗ₜ[F] AdjoinRoot.root p
      simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        AdjoinRoot.liftAlgHom_root]
      rw [hbwd_mk, Polynomial.aeval_X]

private noncomputable def algClosureTensorEquivPi {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E] {m : ℕ} (hm0 : 0 < m)
    (hm : Module.finrank F E = m) :
    AlgebraicClosure F ⊗[F] E ≃ₐ[AlgebraicClosure F] (Fin m → AlgebraicClosure F) := by
  classical
  let F' := AlgebraicClosure F
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hm ▸ hm0)
  let α := (Field.exists_primitive_element F E).choose
  have hα : IntermediateField.adjoin F {α} = ⊤ :=
    (Field.exists_primitive_element F E).choose_spec
  let p := minpoly F α
  have hp_int : IsIntegral F α := Algebra.IsSeparable.isIntegral F α
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable F α
  have hp_monic : p.Monic := minpoly.monic hp_int
  have hp_deg : p.natDegree = m :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα).trans hm
  let eE : E ≃ₐ[F] AdjoinRoot p :=
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv).symm.trans
      (IntermediateField.adjoinRootEquivAdjoin F hp_int).symm
  let eBase : F' ⊗[F] E ≃ₐ[F'] F' ⊗[F] AdjoinRoot p :=
    Algebra.TensorProduct.congr AlgEquiv.refl eE
  let p' : Polynomial F' := p.map (algebraMap F F')
  have hp'_sep : p'.Separable := hp_sep.map
  have hp'_splits : p'.Splits := IsAlgClosed.splits p'
  have hp'_monic : p'.Monic := hp_monic.map (algebraMap F F')
  have hp'_card : p'.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp'_sep),
      ← hp'_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hp_deg]
  let rEquiv : Fin m ≃ p'.roots.toFinset := (Finset.equivFinOfCardEq hp'_card).symm
  let r : Fin m → F' := fun k ↦ (rEquiv k).1
  have hr_inj : Function.Injective r := Subtype.val_injective.comp rEquiv.injective
  have hp'_prod : p' = ∏ k : Fin m, (Polynomial.X - Polynomial.C (r k)) := by
    rw [hp'_splits.eq_prod_roots_of_monic hp'_monic]
    have hnodup : p'.roots = p'.roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hp'_sep)).symm.trans
        (Multiset.toFinset_val _).symm
    conv_lhs => rw [hnodup]
    change (∏ a ∈ p'.roots.toFinset, (Polynomial.X - Polynomial.C a)) =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (r k))
    rw [← Finset.prod_coe_sort p'.roots.toFinset]
    exact (Equiv.prod_comp rEquiv
      (fun a : p'.roots.toFinset ↦ Polynomial.X - Polynomial.C a.1)).symm
  have hcop :
      Pairwise (Function.onFun IsCoprime fun k : Fin m ↦ Polynomial.X - Polynomial.C (r k)) :=
    fun j k hjk ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hr_inj.ne hjk)).isUnit
  have hspan : Ideal.span {p'} = ⨅ k : Fin m, Ideal.span {Polynomial.X - Polynomial.C (r k)} := by
    rw [Ideal.iInf_span_singleton hcop, ← hp'_prod]
  let eCRT : (Polynomial F' ⧸ Ideal.span {p'}) ≃ₐ[F']
      ((k : Fin m) → Polynomial F' ⧸ Ideal.span {Polynomial.X - Polynomial.C (r k)}) :=
    (Ideal.quotientEquivAlgOfEq F' hspan).trans <|
      AlgEquiv.ofRingEquiv
        (f := Ideal.quotientInfRingEquivPiQuotient
          (fun k : Fin m ↦ Ideal.span {Polynomial.X - Polynomial.C (r k)})
          fun j k hjk ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hjk))
        (fun c ↦ by ext k; rfl)
  let ePi : ((k : Fin m) → Polynomial F' ⧸ Ideal.span {Polynomial.X - Polynomial.C (r k)}) ≃ₐ[F']
      (Fin m → F') :=
    AlgEquiv.piCongrRight fun k ↦ Polynomial.quotientSpanXSubCAlgEquiv (r k)
  exact eBase.trans ((tensorAdjoinRootEquivQuotient p).trans (eCRT.trans ePi))

/-- **Main theorem (infinite-field case).** Let `d, n : ℕ`, and let `E / F` be a separable field
extension of degree `m = (n + d).choose n` over an infinite field `F`. Then there exists a point
`P ∈ ℙ^n(E)` not lying on any nonzero degree-`d` hypersurface defined over `F`. -/
theorem thm_main_infinite {F E : Type*} [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] {d n : ℕ}
    (hm : Module.finrank F E = (n + d).choose n) :
    ∃ P : Projectivization E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F,
        f.IsHomogeneous d → f ≠ 0 → P ∉ f.projectiveZeroSet E := by
  by_cases hd0 : d = 0
  · subst hd0
    let v : Fin (n + 1) → E := Pi.single (M := fun _ ↦ E) (0 : Fin (n + 1)) 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (α := E) (by simpa [v] using congrFun h0 0)
    refine ⟨Projectivization.mk E v hv, fun f hf hf0 hmem ↦ ?_⟩
    rw [hf.mem_projectiveZeroSet_mk_iff hv, aeval_eq_algebraMap_coeff_zero_of_isHomogeneous_zero hf,
      map_eq_zero] at hmem
    apply hf0
    ext s
    by_cases hs : s = 0
    · simpa [hs] using hmem
    · have hdeg : s.degree ≠ 0 := fun h ↦ hs (finsupp_eq_zero_of_degree_eq_zero h)
      simpa using hf.coeff_eq_zero hdeg
  have hm0 : 0 < (n + d).choose n := Nat.choose_pos (Nat.le_add_right n d)
  let b := finBasisOfFinrankEq hm0 hm
  let H := orbitConditionForm n d b
  have hH_ne : H ≠ 0 := by
    let F' := AlgebraicClosure F
    obtain ⟨P', hP'⟩ := lem_split_case (F := F') (d := d) (n := n)
    let e := algClosureTensorEquivPi hm0 hm
    let y' : Fin (n + 1) × Fin ((n + d).choose n) → F' := fun p ↦
      (Algebra.TensorProduct.basis F' b).repr (e.symm fun k ↦ (P' k).rep p.1) p.2
    have hy' : MvPolynomial.aeval y' H ≠ 0 := by
      intro h0
      rw [aeval_orbitConditionForm_eq_zero_iff_pi b e P'] at h0
      obtain ⟨f, hf, hf0, hmem⟩ := h0
      obtain ⟨k, hk⟩ := hP' f hf hf0
      exact hk (hmem k)
    intro hH0
    apply hy'
    rw [hH0, map_zero]
  have heval_ne : ¬ ∀ y : Fin (n + 1) × Fin ((n + d).choose n) → F, eval y H = 0 := by
    intro hall
    exact hH_ne (MvPolynomial.funext fun y ↦ by simpa using hall y)
  push Not at heval_ne
  obtain ⟨y, hy⟩ := heval_ne
  let a : Fin (n + 1) → E := fun i ↦ ∑ j, y (i, j) • b j
  let eLid : F ⊗[F] E ≃ₐ[F] E := Algebra.TensorProduct.lid F E
  let aTen : Fin (n + 1) → F ⊗[F] E := fun i ↦ ∑ j, y (i, j) • ((1 : F) ⊗ₜ[F] b j)
  have haTen_eq : ∀ i, eLid (aTen i) = a i := fun i ↦ by
    simp [aTen, a, eLid, map_sum, map_smul]
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hy
    rw [← MvPolynomial.aeval_eq_eval]
    have haTen0 : aTen = 0 := by
      ext i
      apply eLid.injective
      simp [haTen_eq i, ha0]
    rw [aeval_orbitConditionForm_eq_zero_iff b aTen y (fun _ ↦ rfl)]
    refine ⟨X 0 ^ d, ?_, pow_ne_zero d (X_ne_zero 0), ?_⟩
    · simpa using (isHomogeneous_X F (0 : Fin (n + 1))).pow d
    · simp [haTen0, zero_pow hd0]
  refine ⟨Projectivization.mk E a ha_ne, fun f hf hf0 hmem ↦ hy ?_⟩
  rw [← MvPolynomial.aeval_eq_eval, aeval_orbitConditionForm_eq_zero_iff b aTen y (fun _ ↦ rfl)]
  refine ⟨f, hf, hf0, ?_⟩
  rw [hf.mem_projectiveZeroSet_mk_iff ha_ne] at hmem
  apply eLid.injective
  rw [map_zero, ← AlgEquiv.coe_toAlgHom eLid, comp_aeval_apply aTen eLid.toAlgHom f]
  have hcomp_eq : (fun i ↦ eLid.toAlgHom (aTen i)) = a := _root_.funext haTen_eq
  rw [hcomp_eq]
  exact hmem

/-- **Monomial restatement (infinite-field case).** Under the hypotheses of `thm_main_infinite`,
there exist `a₀, …, aₙ ∈ E` such that the `m = (n + d).choose n` degree-`d` monomials
`∏ i, a i ^ s i` are `F`-linearly independent. -/
theorem exists_linearIndependent_monomial_pow_of_infinite {F E : Type*} [Field F] [Infinite F]
    [Field E] [Algebra F E] [Algebra.IsSeparable F E] {d n : ℕ}
    (hm : Module.finrank F E = (n + d).choose n) :
    ∃ a : Fin (n + 1) → E,
      LinearIndependent F (fun s : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i) := by
  let _ : Fintype {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
    Fintype.ofEquiv _ (homogeneousMonomialEquivFin n d)
  obtain ⟨P, hP⟩ := thm_main_infinite hm
  refine ⟨P.rep, Fintype.linearIndependent_iff.mpr fun c hc s₀ ↦ ?_⟩
  let f : MvPolynomial (Fin (n + 1)) F :=
    ∑ s : {s : Fin (n + 1) →₀ ℕ // s.degree = d}, c s • monomial s.1 (1 : F)
  have hf : f.IsHomogeneous d := by
    refine IsHomogeneous.sum Finset.univ _ d fun s _ ↦ ?_
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C _ (c s)).mul (isHomogeneous_monomial _ s.2)
  have haf : MvPolynomial.aeval P.rep f = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hc
    rw [map_smul, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  have hf0 : f = 0 := by
    by_contra hfne
    exact hP f hf hfne ((hf.mem_projectiveZeroSet_iff_aeval_rep P).mpr haf)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (n + 1)) F ↦ p.coeff s₀.1) hf0
  simp only [f, coeff_sum] at hcoeff
  rw [Finset.sum_eq_single s₀] at hcoeff
  · simpa using hcoeff
  · intro s _ hs
    have hne : s.1 ≠ s₀.1 := fun h ↦ hs (Subtype.ext h)
    simp [coeff_monomial, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ s₀))

end MainInfinite

/-! ### 4. Universal Integer Polynomial and Galois-Orbit Description (Section 2 Remark) -/

section GaloisOrbitRemark

/-- The `m × m` integer polynomial matrix `(∏ j, X (i, j) ^ s_k(j))_{i, k}` whose determinant is
the universal polynomial `P_{d, n} ∈ ℤ[x_{ij}]` of the Section 2 remark. -/
noncomputable def universalOrbitMatrix (n d : ℕ) :
    Matrix (Fin ((n + d).choose n)) (Fin ((n + d).choose n))
      (MvPolynomial (Fin ((n + d).choose n) × Fin (n + 1)) ℤ) :=
  Matrix.of fun i k ↦
    ∏ j : Fin (n + 1),
      (X (i, j) : MvPolynomial (Fin ((n + d).choose n) × Fin (n + 1)) ℤ) ^
        ((homogeneousMonomialEquivFin n d k).1 j)

/-- Unfolding formula for `Papers.«arxiv-2310.10361».universalOrbitMatrix`. -/
theorem universalOrbitMatrix_def (n d : ℕ) :
    universalOrbitMatrix n d =
      Matrix.of fun i k ↦
        ∏ j : Fin (n + 1),
          (X (i, j) : MvPolynomial (Fin ((n + d).choose n) × Fin (n + 1)) ℤ) ^
            ((homogeneousMonomialEquivFin n d k).1 j) :=
  rfl

/-- The universal integer homogeneous polynomial
`P_{d, n} ∈ ℤ[x_{ij} | 0 ≤ i < m, 0 ≤ j ≤ n]` from the Section 2 remark
(`hypersurfaces-v8.tex`, lines 234–236). -/
noncomputable def universalOrbitPoly (n d : ℕ) :
    MvPolynomial (Fin ((n + d).choose n) × Fin (n + 1)) ℤ :=
  (universalOrbitMatrix n d).det

/-- Unfolding formula for `Papers.«arxiv-2310.10361».universalOrbitPoly`. -/
theorem universalOrbitPoly_def (n d : ℕ) :
    universalOrbitPoly n d = (universalOrbitMatrix n d).det :=
  rfl

/-- `universalOrbitPoly n d` is homogeneous of degree `((n + d).choose n) * d` over `ℤ`. -/
theorem universalOrbitPoly_isHomogeneous (n d : ℕ) :
    (universalOrbitPoly n d).IsHomogeneous ((n + d).choose n * d) := by
  have hentry : ∀ i k, (universalOrbitMatrix n d i k).IsHomogeneous d := fun i k ↦ by
    have hdeg : (∑ j : Fin (n + 1), (homogeneousMonomialEquivFin n d k).1 j) = d := by
      rw [← Finsupp.degree_eq_sum]
      exact (homogeneousMonomialEquivFin n d k).2
    rw [universalOrbitMatrix_def, Matrix.of_apply]
    simpa [hdeg] using
      IsHomogeneous.prod Finset.univ _ (fun j ↦ (homogeneousMonomialEquivFin n d k).1 j)
        fun j _ ↦ by simpa using (isHomogeneous_X ℤ (i, j)).pow _
  rw [universalOrbitPoly_def, Matrix.det_apply']
  refine IsHomogeneous.sum Finset.univ _ ((n + d).choose n * d) fun σ _ ↦ ?_
  have hprod : (∏ x : Fin ((n + d).choose n), universalOrbitMatrix n d (σ x) x).IsHomogeneous
      ((n + d).choose n * d) := by
    have hsum : (∑ _x : Fin ((n + d).choose n), d) = (n + d).choose n * d := by simp
    rw [← hsum]
    exact IsHomogeneous.prod Finset.univ _ (fun _ ↦ d) fun x _ ↦ hentry (σ x) x
  simpa [Units.smul_def, zsmul_eq_mul] using
    (isHomogeneous_C _ (Equiv.Perm.sign σ : ℤ)).mul hprod

/-- **First part of the Section 2 remark (affine coordinates):** over any field `K`,
`P_{d, n}(x_{ij}) = 0` holds if and only if the `m = (n + d).choose n` points `x i ∈ K^{n + 1}`
all lie on a common nonzero degree-`d` homogeneous polynomial over `K`. -/
theorem aeval_universalOrbitPoly_eq_zero_iff {K : Type*} [Field K] {n d : ℕ}
    (x : Fin ((n + d).choose n) → Fin (n + 1) → K) :
    MvPolynomial.aeval (Function.uncurry x) (universalOrbitPoly n d) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) K,
        f.IsHomogeneous d ∧ f ≠ 0 ∧ ∀ i, MvPolynomial.eval (x i) f = 0 := by
  let A : Matrix (Fin ((n + d).choose n)) (Fin ((n + d).choose n)) K :=
    Matrix.of fun i k ↦ ∏ j : Fin (n + 1), x i j ^ ((homogeneousMonomialEquivFin n d k).1 j)
  have hdet : MvPolynomial.aeval (Function.uncurry x) (universalOrbitPoly n d) = A.det := by
    rw [universalOrbitPoly_def, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i k
    simp [universalOrbitMatrix_def, A, map_prod, map_pow]
  rw [hdet, Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨c, hc0, hAc⟩
    let f : MvPolynomial (Fin (n + 1)) K :=
      ∑ k : Fin ((n + d).choose n), monomial (homogeneousMonomialEquivFin n d k).1 (c k)
    refine ⟨f, ?_, ?_, fun i ↦ ?_⟩
    · exact IsHomogeneous.sum Finset.univ _ d fun k _ ↦
        isHomogeneous_monomial (c k) (homogeneousMonomialEquivFin n d k).2
    · intro hf0
      apply hc0
      ext k
      have hcoeff := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦
        p.coeff (homogeneousMonomialEquivFin n d k).1) hf0
      simp only [f, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at hcoeff
      rw [Finset.sum_eq_single k] at hcoeff
      · simpa using hcoeff
      · intro k' _ hk'
        have hne : (homogeneousMonomialEquivFin n d k').1 ≠
            (homogeneousMonomialEquivFin n d k).1 :=
          fun h ↦ hk' ((homogeneousMonomialEquivFin n d).injective (Subtype.ext h))
        simp [coeff_monomial, hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ k))
    · have hrow := congrFun hAc i
      simp only [f, map_sum, eval_monomial, Pi.zero_apply, Matrix.mulVec, dotProduct, A,
        Matrix.of_apply] at hrow ⊢
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hrow
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), mul_comm]
  · rintro ⟨f, hf, hf0, hfeval⟩
    let c : Fin ((n + d).choose n) → K := fun k ↦ f.coeff (homogeneousMonomialEquivFin n d k).1
    have hf_sum : f = ∑ k : Fin ((n + d).choose n),
        monomial (homogeneousMonomialEquivFin n d k).1 (c k) := by
      ext s
      rw [coeff_sum]
      by_cases hs : s.degree = d
      · let k := (homogeneousMonomialEquivFin n d).symm ⟨s, hs⟩
        rw [Finset.sum_eq_single k]
        · simp [c, k]
        · intro k' _ hk'
          have hne : (homogeneousMonomialEquivFin n d k').1 ≠ s := fun h ↦ by
            apply hk'
            apply (homogeneousMonomialEquivFin n d).injective
            apply Subtype.ext
            simpa [k] using h
          simp [coeff_monomial, hne]
        · exact fun h ↦ False.elim (h (Finset.mem_univ k))
      · rw [hf.coeff_eq_zero hs]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hne : (homogeneousMonomialEquivFin n d k).1 ≠ s :=
          fun h ↦ hs (h ▸ (homogeneousMonomialEquivFin n d k).2)
        simp [coeff_monomial, hne]
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      apply hf0
      rw [hf_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [congrFun hc0 k]
      simp
    · ext i
      have hi := hfeval i
      rw [hf_sum, map_sum] at hi
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hi
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), mul_comm]

/-- **First part of the Section 2 remark (projective coordinates):** over any field `K`,
`m = (n + d).choose n` points `P i ∈ ℙⁿ(K)` all lie on a common degree-`d` hypersurface over `K`
if and only if `P_{d, n}` vanishes on their homogeneous coordinate representatives. -/
theorem aeval_universalOrbitPoly_eq_zero_iff_projectivization {K : Type*} [Field K] {n d : ℕ}
    (P : Fin ((n + d).choose n) → Projectivization K (Fin (n + 1) → K)) :
    MvPolynomial.aeval (Function.uncurry fun i ↦ (P i).rep) (universalOrbitPoly n d) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) K,
        f.IsHomogeneous d ∧ f ≠ 0 ∧ ∀ i, P i ∈ f.projectiveZeroSet K := by
  rw [aeval_universalOrbitPoly_eq_zero_iff]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [hf.mem_projectiveZeroSet_iff_aeval_rep, MvPolynomial.aeval_eq_eval]

/-- For a finite Galois extension `L / F` containing an intermediate field `E / F`, the index of
`G₀ = Gal(L / E)` in `G = Gal(L / F)` equals `[E : F]`. -/
theorem index_fixingSubgroup_eq_finrank (F E L : Type*) [Field F] [Field E] [Algebra F E]
    [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [FiniteDimensional F L] [IsGalois F L] :
    ((IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup).index = Module.finrank F E := by
  let K_E : IntermediateField F L := (IsScalarTower.toAlgHom F E L).fieldRange
  let G₀ : Subgroup (L ≃ₐ[F] L) := K_E.fixingSubgroup
  have _ : IsGalois K_E L := IsGalois.tower_top_of_isGalois F K_E L
  have _ : FiniteDimensional K_E L := Module.Finite.of_restrictScalars_finite F K_E L
  have hcardG : Nat.card (L ≃ₐ[F] L) = Module.finrank F L := IsGalois.card_aut_eq_finrank F L
  have hcardG₀ : Nat.card G₀ = Module.finrank K_E L := by
    rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv K_E).toEquiv,
      IsGalois.card_aut_eq_finrank K_E L]
  have hmul : G₀.index * Nat.card G₀ = Nat.card (L ≃ₐ[F] L) := Subgroup.index_mul_card G₀
  have htower : Module.finrank F K_E * Module.finrank K_E L = Module.finrank F L :=
    Module.finrank_mul_finrank F K_E L
  have hKE_eq : Module.finrank F K_E = Module.finrank F E :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E L)).toLinearEquiv.finrank_eq.symm
  have hpos : 0 < Module.finrank K_E L := Module.finrank_pos
  rw [hcardG₀, hcardG, ← htower, hKE_eq] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- When `[E : F] = m` inside a finite Galois extension `L / F`, there exist `m` left-coset
representatives `σ : Fin m → (L ≃ₐ[F] L)` of `G₀ = Gal(L / E)` in `G = Gal(L / F)`. -/
theorem exists_bijective_leftCoset_reps (F E L : Type*) [Field F] [Field E] [Algebra F E]
    [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [FiniteDimensional F L] [IsGalois F L] {m : ℕ} (hm : Module.finrank F E = m) :
    ∃ σ : Fin m → (L ≃ₐ[F] L),
      Function.Bijective (fun i ↦
        (σ i : (L ≃ₐ[F] L) ⧸ (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup)) := by
  let G₀ := (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup
  have _ : FiniteDimensional F E := Module.Finite.of_injective
    (IsScalarTower.toAlgHom F E L).toLinearMap (IsScalarTower.toAlgHom F E L).injective
  have hcard : Nat.card ((L ≃ₐ[F] L) ⧸ G₀) = m := by
    change G₀.index = m
    rw [index_fixingSubgroup_eq_finrank F E L, hm]
  have _ : Finite ((L ≃ₐ[F] L) ⧸ G₀) := Nat.finite_of_card_ne_zero (by
    rw [hcard, ← hm]; exact Module.finrank_pos.ne')
  let e : Fin m ≃ ((L ≃ₐ[F] L) ⧸ G₀) := (Finite.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (QuotientGroup.mk_surjective (e i)).choose, ?_⟩
  have hfun : (fun i : Fin m ↦
      ((QuotientGroup.mk_surjective (e i)).choose : (L ≃ₐ[F] L) ⧸ G₀)) = e := by
    ext i
    exact (QuotientGroup.mk_surjective (e i)).choose_spec
  rw [hfun]
  exact e.bijective

/-- **Second part of the Section 2 remark (determinantal proportionality):** for any `F`-basis `b`
of `E`, any complete system `σ₁, …, σₘ` of left-coset representatives of `G₀ = Gal(L / E)` in
`G = Gal(L / F)`, and any `a = (a₀, …, aₙ) ∈ E^{n + 1}` with `F`-basis coordinates `y`, the
Galois-conjugate evaluation `P_{d, n}(σ₁(a), …, σₘ(a))` equals `det(σ_i(b_t)) · H(y)`, with
`det(σ_i(b_t)) ≠ 0`. -/
theorem aeval_universalOrbitPoly_galoisOrbit_eq {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {n d : ℕ} (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (σ : Fin ((n + d).choose n) → (L ≃ₐ[F] L))
    (hσ : Function.Bijective
      (fun i ↦ (σ i : (L ≃ₐ[F] L) ⧸ (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup)))
    (a : Fin (n + 1) → E) (y : Fin (n + 1) × Fin ((n + d).choose n) → F)
    (ha : ∀ j, a j = ∑ t, y (j, t) • b t) :
    (Matrix.of fun i t ↦ σ i (algebraMap E L (b t))).det ≠ 0 ∧
      MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
          (universalOrbitPoly n d) =
        (Matrix.of fun i t ↦ σ i (algebraMap E L (b t))).det *
          algebraMap F L (MvPolynomial.eval y (orbitConditionForm n d b)) := by
  let m := (n + d).choose n
  let τ : Fin m → (E →ₐ[F] L) := fun i ↦ (σ i).toAlgHom.comp (IsScalarTower.toAlgHom F E L)
  have hτ_inj : Function.Injective τ := by
    intro i₁ i₂ hEq
    apply hσ.1
    change QuotientGroup.mk (σ i₁) = QuotientGroup.mk (σ i₂)
    rw [QuotientGroup.eq]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    have hx := AlgHom.congr_fun hEq x
    simp only [τ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hx
    change (σ i₁)⁻¹ (σ i₂ (algebraMap E L x)) = algebraMap E L x
    rw [← hx]
    exact (σ i₁).symm_apply_apply _
  let B : Matrix (Fin m) (Fin m) L := Matrix.of fun i t ↦ τ i (b t)
  have hB_det : B.det ≠ 0 := by
    intro h0
    rw [← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff] at h0
    obtain ⟨c, hc0, hBc⟩ := h0
    have hli : LinearIndependent L (fun i : Fin m ↦ (τ i).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap F E L).comp τ hτ_inj
    have hsum0 : ∑ i : Fin m, c i • (τ i).toLinearMap = 0 := by
      ext x
      rw [← b.sum_repr x, map_sum, LinearMap.zero_apply]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, AlgHom.toLinearMap_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hrow := congrFun hBc t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
        Pi.zero_apply] at hrow
      have hinner : ∑ i : Fin m, c i • τ i (b t) = 0 := by
        simpa [smul_eq_mul, mul_comm] using hrow
      rw [hinner, smul_zero]
    have hcz := Fintype.linearIndependent_iff.mp hli c hsum0
    exact hc0 (funext hcz)
  let M_gal : Matrix (Fin m) (Fin m) L :=
    Matrix.of fun i k ↦ ∏ j : Fin (n + 1), τ i (a j) ^ ((homogeneousMonomialEquivFin n d k).1 j)
  let M_H : Matrix (Fin m) (Fin m) L :=
    Matrix.of fun k t ↦ algebraMap F L (MvPolynomial.eval y (orbitMonomialMatrix n d b k t))
  have hentry : ∀ k, (∏ j : Fin (n + 1), a j ^ ((homogeneousMonomialEquivFin n d k).1 j)) =
      ∑ t : Fin m, MvPolynomial.eval y (orbitMonomialMatrix n d b k t) • b t := by
    intro k
    let eLid : F ⊗[F] E ≃ₐ[F] E := Algebra.TensorProduct.lid F E
    let aTen : Fin (n + 1) → F ⊗[F] E := fun j ↦ ∑ t, y (j, t) • ((1 : F) ⊗ₜ[F] b t)
    have haTen : ∀ j, eLid (aTen j) = a j := fun j ↦ by
      simp [aTen, ha j, eLid, map_sum, map_smul]
    have hmat := aeval_orbitMonomialMatrix_apply (F' := F) n d b aTen y (fun _ ↦ rfl) k
    have hrepr := (Algebra.TensorProduct.basis F b).sum_repr
      (∏ j : Fin (n + 1), aTen j ^ ((homogeneousMonomialEquivFin n d k).1 j))
    have hmap := congrArg eLid hrepr
    simp only [map_sum, map_prod, map_pow, haTen] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← MvPolynomial.aeval_eq_eval, hmat t, Algebra.TensorProduct.basis_apply,
      map_smul, Algebra.TensorProduct.lid_tmul, one_smul]
  have hmat_mul : M_gal = B * M_H.transpose := by
    ext i k
    simp only [M_gal, Matrix.mul_apply, B, M_H, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (∏ j : Fin (n + 1), τ i (a j) ^ ((homogeneousMonomialEquivFin n d k).1 j)) =
        τ i (∏ j : Fin (n + 1), a j ^ ((homogeneousMonomialEquivFin n d k).1 j)) := by
      simp [map_prod, map_pow]
    rw [h1, hentry k, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, Algebra.smul_def, mul_comm]
  have hdet_gal :
      MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
          (universalOrbitPoly n d) = M_gal.det := by
    rw [universalOrbitPoly_def, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i k
    simp [universalOrbitMatrix_def, M_gal, τ, map_prod, map_pow]
  have hdet_H : M_H.det = algebraMap F L (MvPolynomial.eval y (orbitConditionForm n d b)) := by
    rw [orbitConditionForm_def, ← MvPolynomial.aeval_eq_eval, ← AlgHom.coe_toRingHom,
      RingHom.map_det, RingHom.map_det]
    congr 1
  refine ⟨hB_det, ?_⟩
  rw [hdet_gal, hmat_mul, Matrix.det_mul, Matrix.det_transpose, hdet_H]
  rfl

/-- **Second part of the Section 2 remark (vanishing equivalence with `H`):** for left-coset
representatives `σ₁, …, σₘ` of `G₀ = Gal(L / E)` in `G = Gal(L / F)`, the Galois-orbit evaluation
`P_{d, n}(σ₁(a), …, σₘ(a))` vanishes if and only if `H(y) = 0`. -/
theorem aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff_orbitConditionForm
    {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {n d : ℕ} (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (σ : Fin ((n + d).choose n) → (L ≃ₐ[F] L))
    (hσ : Function.Bijective
      (fun i ↦ (σ i : (L ≃ₐ[F] L) ⧸ (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup)))
    (a : Fin (n + 1) → E) (y : Fin (n + 1) × Fin ((n + d).choose n) → F)
    (ha : ∀ j, a j = ∑ t, y (j, t) • b t) :
    MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
        (universalOrbitPoly n d) = 0 ↔
      MvPolynomial.eval y (orbitConditionForm n d b) = 0 := by
  obtain ⟨hB0, hEq⟩ := aeval_universalOrbitPoly_galoisOrbit_eq b σ hσ a y ha
  rw [hEq, mul_eq_zero, or_iff_right hB0, map_eq_zero]

/-- **Second part of the Section 2 remark (hypersurface avoidance via Galois orbit):**
`P_{d, n}(σ₁(a), …, σₘ(a)) = 0` holds if and only if `a ∈ E^{n + 1}` lies on a nonzero degree-`d`
homogeneous polynomial defined over `F`. -/
theorem aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff
    {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {n d : ℕ} (b : Module.Basis (Fin ((n + d).choose n)) F E)
    (σ : Fin ((n + d).choose n) → (L ≃ₐ[F] L))
    (hσ : Function.Bijective
      (fun i ↦ (σ i : (L ≃ₐ[F] L) ⧸ (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup)))
    (a : Fin (n + 1) → E) :
    MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
        (universalOrbitPoly n d) = 0 ↔
      ∃ f : MvPolynomial (Fin (n + 1)) F,
        f.IsHomogeneous d ∧ f ≠ 0 ∧ MvPolynomial.aeval a f = 0 := by
  let y : Fin (n + 1) × Fin ((n + d).choose n) → F := fun p ↦ b.repr (a p.1) p.2
  have ha : ∀ j, a j = ∑ t, y (j, t) • b t := fun j ↦ (b.sum_repr (a j)).symm
  rw [aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff_orbitConditionForm b σ hσ a y ha]
  let eLid : F ⊗[F] E ≃ₐ[F] E := Algebra.TensorProduct.lid F E
  let aTen : Fin (n + 1) → F ⊗[F] E := fun j ↦ ∑ t, y (j, t) • ((1 : F) ⊗ₜ[F] b t)
  have haTen : ∀ j, eLid (aTen j) = a j := fun j ↦ by
    simp [aTen, ha j, eLid, map_sum, map_smul]
  rw [← MvPolynomial.aeval_eq_eval, aeval_orbitConditionForm_eq_zero_iff b aTen y (fun _ ↦ rfl)]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcomp : eLid (MvPolynomial.aeval aTen f) = MvPolynomial.aeval a f := by
    rw [← AlgEquiv.coe_toAlgHom eLid, comp_aeval_apply aTen eLid.toAlgHom f]
    have heq : (fun i ↦ eLid.toAlgHom (aTen i)) = a := _root_.funext haTen
    rw [heq]
  rw [← hcomp, map_eq_zero_iff eLid eLid.injective]

/-- **Packaged Section 2 remark over the normal closure `E^{\mathrm{norm}}`:** for any separable
field extension `E / F` of degree `m = (n + d).choose n` and any normal closure `L` of `E / F`
(`[IsNormalClosure F E L]`), the subgroup `G₀ = Gal(L / E)` of `G = Gal(L / F)` has index `m`,
admits `m` left-coset representatives `σ₁, …, σₘ`, and evaluating the universal integer polynomial
`P_{d, n}` at `(σ₁(a), …, σₘ(a))` agrees up to a nonzero scalar with `H(y)` and vanishes iff `a`
lies on a degree-`d` hypersurface over `F`. -/
theorem remark_normalClosure_galoisOrbit {F E L : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsNormalClosure F E L] {n d : ℕ}
    (hm : Module.finrank F E = (n + d).choose n) :
    ((IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup).index = (n + d).choose n ∧
    ∃ σ : Fin ((n + d).choose n) → (L ≃ₐ[F] L),
      Function.Bijective
        (fun i ↦ (σ i : (L ≃ₐ[F] L) ⧸ (IsScalarTower.toAlgHom F E L).fieldRange.fixingSubgroup)) ∧
      ∀ (b : Module.Basis (Fin ((n + d).choose n)) F E)
        (a : Fin (n + 1) → E) (y : Fin (n + 1) × Fin ((n + d).choose n) → F),
        (∀ j, a j = ∑ t, y (j, t) • b t) →
        (MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
            (universalOrbitPoly n d) = 0 ↔
          MvPolynomial.eval y (orbitConditionForm n d b) = 0) ∧
        (MvPolynomial.aeval (Function.uncurry fun i j ↦ σ i (algebraMap E L (a j)))
            (universalOrbitPoly n d) = 0 ↔
          ∃ f : MvPolynomial (Fin (n + 1)) F,
            f.IsHomogeneous d ∧ f ≠ 0 ∧ MvPolynomial.aeval a f = 0) := by
  have hm0 : 0 < (n + d).choose n := Nat.choose_pos (Nat.le_add_right n d)
  have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (hm ▸ hm0)
  have _ : Normal F L := IsNormalClosure.normal (F := F) (K := E) (L := L)
  have _ : FiniteDimensional F L := by
    have htop : IntermediateField.normalClosure F E L = ⊤ :=
      ((Algebra.IsAlgebraic.isNormalClosure_iff (F := F) (K := E) (L := L)).mp inferInstance).2
    have hfin : FiniteDimensional F (IntermediateField.normalClosure F E L) :=
      normalClosure.is_finiteDimensional F E L
    let e : (IntermediateField.normalClosure F E L) ≃ₐ[F] L :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    exact Module.Finite.equiv e.toLinearEquiv
  have _ : Algebra.IsSeparable F L := by
    rw [← separableClosure.eq_top_iff]
    refine eq_top_iff.mpr ?_
    rw [← IsNormalClosure.adjoin_rootSet (F := F) (K := E) (L := L)]
    refine iSup_le fun x ↦ IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_
    have hroot : Polynomial.aeval y (minpoly F x) = 0 := (Polynomial.mem_rootSet.mp hy).2
    have hsep_x : (minpoly F x).Separable := Algebra.IsSeparable.isSeparable F x
    exact mem_separableClosure_iff.mpr (hsep_x.of_dvd (minpoly.dvd F y hroot))
  have _ : IsGalois F L := {}
  refine ⟨by rw [index_fixingSubgroup_eq_finrank F E L, hm], ?_⟩
  obtain ⟨σ, hσ⟩ := exists_bijective_leftCoset_reps F E L hm
  exact ⟨σ, hσ, fun b a y ha ↦
    ⟨aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff_orbitConditionForm b σ hσ a y ha,
     aeval_universalOrbitPoly_galoisOrbit_eq_zero_iff b σ hσ a⟩⟩

end GaloisOrbitRemark

end Papers.arxiv_2310_10361
