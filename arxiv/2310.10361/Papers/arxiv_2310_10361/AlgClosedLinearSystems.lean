module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v8, https://arxiv.org/abs/2310.10361v8, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LinearSystem.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import PaperLib.AlgebraicGeometry.LinearSystem.BertiniTheorem
import PaperLib.AlgebraicGeometry.LinearSystem.SegreDimension
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Papers.arxiv_2310_10361.CombinatorialBounds
import Papers.arxiv_2310_10361.FiniteLinearSystems
import Papers.arxiv_2310_10361.InfiniteCase
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Maximal Dimensions of Linear Systems Over Algebraically Closed Fields (`arXiv:2310.10361`, §8)

Formalization of Section 8 (`\label{sect:irred-alg-closed}`), `\label{prop:irreducible}`, and
`\label{rem.harmless}` of Shamil Asgarli, Dragos Ghioca, and Zinovy Reichstein, *Linear system of
hypersurfaces passing through a Galois orbit* (`arXiv:2310.10361`,
`hypersurfaces-v8.tex`, lines 783–898).

Let $n, d \ge 2$, $m = \binom{n + d}{n}$, $r = \binom{n + d - 1}{n}$, and $F$ be an algebraically
closed field. Representing an $F$-linear system of degree-$d$ hypersurfaces in $\mathbb{P}^n$ of
projective dimension $t$ as a projective subspace
`L : Projectivization.Subspace F (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d)` with
`Module.finrank F L.submodule = t + 1`:

1. **Part (a) (`prop_irreducible_a`)**: the fixed-hyperplane system $\mathcal{L}_{\mathrm{red}}$
   has projective dimension $r - 1$ (`finrank = r`) and every $F$-member is reducible over $F$.
2. **Part (b) (`prop_irreducible_b`)**: every $F$-linear system of projective dimension $\ge r$
   (`r < finrank F L.submodule`) contains an irreducible $F$-member, proved via Bertini's theorem
   for reducible linear systems (`exists_irreducible_rep_mem_subspace_of_choose_lt_finrank`).
3. **Part (c) (`prop_irreducible_c`)**: for each $1 \le i \le \lfloor d/2 \rfloor$, polynomial
   multiplication induces $F[Y_\mu] \to S_{\sigma_i, \tau_i}(F)$ whose kernel is a proper
   homogeneous ideal cutting out the $(i, d - i)$-reducible cone, with quotient Krull dimension at
   most $\binom{n + i}{n} + \binom{n + d - i}{n} - 1 \le r + n$ (maximized at $i = 1$ via
   `lem_1001_b`). Simultaneous hyperplane-avoidance dimension drop
   (`MvPolynomial.exists_submodule_disjoint_zeroLocus`) produces an $(m - r - n - 1)$-dimensional
   linear system $\mathcal{L}_{\mathrm{irr}}$ (`finrank = m - r - n`) whose every $F$-member is
   irreducible over $F$.
4. **Part (d) (`prop_irreducible_d`)**: any $F$-linear system of projective dimension
   $\ge m - r - n$ (`m - r - n < finrank F L.submodule`) is cut out by
   $k < r + n = \binom{n + 1}{n} + \binom{n + d - 1}{n} - 1$ linear forms; pulling them back to the
   Segre cone via `MvPolynomial.exists_segre_eval_eq_zero_of_lt` yields a nonzero
   $(1, d - 1)$-reducible member.
5. **Harmlessness remark & witness (`rem_harmless_deg_one`, `rem_harmless_dim_one`,
   `prop_irreducible_algClosure_rat_witness`)**: degree-$1$ forms are always irreducible, binary
   forms of degree $d \ge 2$ over an algebraically closed field are always reducible, and
   `(n, d) = (2, 2)` over `AlgebraicClosure ℚ` witnesses joint intended-domain non-vacuity.

## Main declarations

* `Papers.«arxiv-2310.10361».prop_irreducible_a`
* `Papers.«arxiv-2310.10361».prop_irreducible_b`
* `Papers.«arxiv-2310.10361».prop_irreducible_c`
* `Papers.«arxiv-2310.10361».prop_irreducible_d`
* `Papers.«arxiv-2310.10361».prop_irreducible`
* `Papers.«arxiv-2310.10361».rem_harmless_deg_one`,
  `Papers.«arxiv-2310.10361».rem_harmless_dim_one`
* `Papers.«arxiv-2310.10361».prop_irreducible_algClosure_rat_witness`

## Source correspondence

`hypersurfaces-v8.tex` (Section 8, lines 783–898):
* `\label{prop:irreducible}`(a): `Papers.«arxiv-2310.10361».prop_irreducible_a`.
* `\label{prop:irreducible}`(b): `Papers.«arxiv-2310.10361».prop_irreducible_b`.
* `\label{prop:irreducible}`(c): `Papers.«arxiv-2310.10361».prop_irreducible_c`.
* `\label{prop:irreducible}`(d): `Papers.«arxiv-2310.10361».prop_irreducible_d`.
* `\label{prop:irreducible}` (unified): `Papers.«arxiv-2310.10361».prop_irreducible`.
* `\label{rem.harmless}` (lines 895–898): `Papers.«arxiv-2310.10361».rem_harmless_deg_one`,
  `Papers.«arxiv-2310.10361».rem_harmless_dim_one`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Monomial Coordinates, Binomial Bounds, and Multiplication Segre Ideals -/

section SegreReducibleLocus

private abbrev DegMon (n k : ℕ) : Type :=
  {s : Fin (n + 1) →₀ ℕ // s.degree = k}

@[instance_reducible]
private noncomputable def fintypeDegMon (n k : ℕ) : Fintype (DegMon n k) :=
  Fintype.ofEquiv (Fin ((n + k).choose n)) (homogeneousMonomialEquivFin n k)

private lemma card_degMon (n k : ℕ) :
    let _ := fintypeDegMon n k
    Fintype.card (DegMon n k) = (n + k).choose n := by
  let _ := fintypeDegMon n k
  exact (Fintype.card_congr (homogeneousMonomialEquivFin n k).symm).trans (Fintype.card_fin _)

private lemma natCard_degMon (n k : ℕ) : Nat.card (DegMon n k) = (n + k).choose n := by
  let _ := fintypeDegMon n k
  rw [Nat.card_eq_fintype_card]
  exact card_degMon n k

private lemma nonempty_degMon (n k : ℕ) : Nonempty (DegMon n k) :=
  ⟨⟨Finsupp.single 0 k, by simp [Finsupp.degree_single]⟩⟩

private noncomputable def homogCoordEquiv (F : Type*) [Field F] (n k : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) F k ≃ₗ[F] (DegMon n k → F) := by
  let _ := fintypeDegMon n k
  exact
    { toFun := fun f s ↦ (f : MvPolynomial (Fin (n + 1)) F).coeff s.1
      map_add' := fun f g ↦ by ext s; simp
      map_smul' := fun c f ↦ by ext s; simp
      invFun := fun c ↦
        ⟨∑ s : DegMon n k, monomial s.1 (c s),
          (mem_homogeneousSubmodule k _).mpr <|
            IsHomogeneous.sum Finset.univ _ k fun s _ ↦ isHomogeneous_monomial (c s) s.2⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        ext t
        rw [coeff_sum]
        by_cases ht : t.degree = k
        · let t' : DegMon n k := ⟨t, ht⟩
          rw [Finset.sum_eq_single t']
          · simp [t']
          · intro s _ hs
            have hne : s.1 ≠ t := fun h ↦ hs (Subtype.ext h)
            simp [coeff_monomial, hne]
          · intro h
            exact False.elim (h (Finset.mem_univ t'))
        · rw [f.2.coeff_eq_zero ht]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : s.1 ≠ t := fun h ↦ ht (h ▸ s.2)
          simp [coeff_monomial, hne]
      right_inv := fun c ↦ by
        ext s
        simp only [coeff_sum]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht
          have hne : t.1 ≠ s.1 := fun h ↦ ht (Subtype.ext h)
          simp [coeff_monomial, hne]
        · intro h
          exact False.elim (h (Finset.mem_univ s)) }

private lemma sum_monomial_coeff_eq {F : Type*} [Field F] {n k : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous k) :
    let _ := fintypeDegMon n k
    ∑ s : DegMon n k, monomial s.1 (f.coeff s.1) = f := by
  let _ := fintypeDegMon n k
  exact congrArg Subtype.val
    ((homogCoordEquiv F n k).left_inv ⟨f, (mem_homogeneousSubmodule k f).mpr hf⟩)

private lemma sum_choose_le_one_add_pred {n d i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (h2i : 2 * i ≤ d) :
    (n + i).choose n + (n + (d - i)).choose n ≤ (n + 1).choose n + (n + d - 1).choose n := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hsub : n + (d - 1) = n + d - 1 := by omega
    rw [hsub]
  · have hdiff := lem_1001_b (i := i - 1) (n := n) (d := d) (by omega) hn (by omega)
    rw [show i - 1 + 1 = i by omega, combN_def, combN_def] at hdiff
    have hsub : n + d - i = n + (d - i) := by omega
    rw [hsub] at hdiff
    omega

private lemma choose_pred_add_n_lt_choose {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (n + d - 1).choose n + n < (n + d).choose n := by
  rcases n with _ | n'
  · omega
  rcases d with _ | d'
  · omega
  have h1 : n' + 1 + (d' + 1) - 1 = n' + 1 + d' := by omega
  have h2 : n' + 1 + (d' + 1) = (n' + 1 + d') + 1 := by omega
  have hsplit : (n' + 1 + (d' + 1)).choose (n' + 1) =
      (n' + 1 + d').choose n' + (n' + 1 + d').choose (n' + 1) := by
    rw [h2, Nat.choose_succ_succ']
  have hmono : (n' + 2).choose n' ≤ (n' + 1 + d').choose n' :=
    Nat.choose_le_choose n' (by omega)
  have hsymm : (n' + 2).choose n' = (n' + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : n' ≤ n' + 2)]
    congr 1
    omega
  have htwo : n' + 2 ≤ (n' + 2).choose 2 := by
    rw [Nat.choose_two_right, show n' + 2 - 1 = n' + 1 by omega]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left (n' + 2) (by omega))
  rw [h1, hsplit]
  omega

private noncomputable def mulSegreHom (F : Type*) [Field F] (n d i : ℕ) :
    MvPolynomial (DegMon n d) F →ₐ[F] segreSubalgebra F (DegMon n i) (DegMon n (d - i)) := by
  let _ := fintypeDegMon n i
  let _ := fintypeDegMon n (d - i)
  exact MvPolynomial.aeval fun s : DegMon n d ↦
    ∑ p : DegMon n i × DegMon n (d - i),
      if p.1.1 + p.2.1 = s.1 then SegreSubalgebra.gen p.1 p.2 else 0

private lemma mulSegreHom_X_val (F : Type*) [Field F] (n d i : ℕ) (s : DegMon n d) :
    let _ := fintypeDegMon n i
    let _ := fintypeDegMon n (d - i)
    ((mulSegreHom F n d i (X s) : segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
      MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F) =
      ∑ p : DegMon n i × DegMon n (d - i),
        if p.1.1 + p.2.1 = s.1 then segreGen (R := F) p.1 p.2 else 0 := by
  let _ := fintypeDegMon n i
  let _ := fintypeDegMon n (d - i)
  change (segreSubalgebra F (DegMon n i) (DegMon n (d - i))).val (mulSegreHom F n d i (X s)) = _
  simp only [mulSegreHom, aeval_X, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · exact SegreSubalgebra.coe_gen p.1 p.2
  · exact map_zero _

private lemma isHomogeneous_mulSegreHom_X (F : Type*) [Field F] (n d i : ℕ) (s : DegMon n d) :
    ((mulSegreHom F n d i (X s) : segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
      MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F).IsHomogeneous 2 := by
  let _ := fintypeDegMon n i
  let _ := fintypeDegMon n (d - i)
  rw [mulSegreHom_X_val]
  refine IsHomogeneous.sum Finset.univ _ 2 fun p _ ↦ ?_
  split_ifs
  · rw [segreGen_def]
    exact (isHomogeneous_X F _).mul (isHomogeneous_X F _)
  · exact isHomogeneous_zero _ _ 2

private lemma isHomogeneous_mulSegreHom_of_isHomogeneous {F : Type*} [Field F] {n d i k : ℕ}
    {q : MvPolynomial (DegMon n d) F} (hq : q.IsHomogeneous k) :
    ((mulSegreHom F n d i q : segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
      MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F).IsHomogeneous (2 * k) := by
  have hval : ((mulSegreHom F n d i q : segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
      MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F) =
      aeval (fun s : DegMon n d ↦
        ((mulSegreHom F n d i (X s) :
          segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
          MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F)) q := by
    have hcomp : ((segreSubalgebra F (DegMon n i) (DegMon n (d - i))).val.comp
        (mulSegreHom F n d i)) =
        aeval (fun s : DegMon n d ↦
          ((mulSegreHom F n d i (X s) :
            segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
            MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F)) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp
    exact congrArg (fun φ ↦ φ q) hcomp
  rw [hval, q.as_sum, map_sum]
  refine IsHomogeneous.sum q.support _ (2 * k) fun u hu ↦ ?_
  have hu_deg : u.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hu)
  rw [aeval_monomial]
  have hprod : (u.prod fun s e ↦ ((mulSegreHom F n d i (X s) :
      segreSubalgebra F (DegMon n i) (DegMon n (d - i))) :
      MvPolynomial (DegMon n i ⊕ DegMon n (d - i)) F) ^ e).IsHomogeneous (2 * k) := by
    rw [Finsupp.prod]
    have hsum_deg : ∑ s ∈ u.support, 2 * u s = 2 * k := by
      rw [← Finset.mul_sum]
      exact congrArg (2 * ·) (by simpa [Finsupp.degree_apply] using hu_deg)
    rw [← hsum_deg]
    exact IsHomogeneous.prod u.support _ (fun s ↦ 2 * u s) fun s _ ↦ by
      simpa [mul_comm] using (isHomogeneous_mulSegreHom_X F n d i s).pow (u s)
  simpa [Algebra.smul_def] using (isHomogeneous_C _ (q.coeff u)).mul hprod

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isHomogeneous_ker_mulSegreHom (F : Type*) [Field F] (n d i : ℕ) :
    (RingHom.ker (mulSegreHom F n d i).toRingHom).IsHomogeneous
      (homogeneousSubmodule (DegMon n d) F) := by
  classical
  intro k q hq
  rw [RingHom.mem_ker] at hq ⊢
  let 𝒜 := homogeneousSubmodule (DegMon n d) F
  let ℬ := homogeneousSubmodule (DegMon n i ⊕ DegMon n (d - i)) F
  let valHom := (segreSubalgebra F (DegMon n i) (DegMon n (d - i))).val
  by_cases hk : k ∈ (DirectSum.decompose 𝒜 q).support
  · have hsum0 : ∑ j ∈ (DirectSum.decompose 𝒜 q).support,
        valHom (mulSegreHom F n d i (DirectSum.decompose 𝒜 q j : MvPolynomial (DegMon n d) F)) =
        0 := by
      rw [← map_sum, ← map_sum, DirectSum.sum_support_decompose 𝒜 q]
      rw [show mulSegreHom F n d i q = 0 from hq, map_zero]
    have hcomp := congrArg (GradedRing.proj ℬ (2 * k)) hsum0
    rw [map_zero, map_sum, Finset.sum_eq_single k] at hcomp
    · have hhom : valHom (mulSegreHom F n d i
          (DirectSum.decompose 𝒜 q k : MvPolynomial (DegMon n d) F)) ∈ ℬ (2 * k) :=
        (mem_homogeneousSubmodule (2 * k) _).mpr <|
          isHomogeneous_mulSegreHom_of_isHomogeneous (F := F) (n := n) (d := d) (i := i)
            ((mem_homogeneousSubmodule k _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 q k)))
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hhom] at hcomp
      exact Subtype.ext hcomp
    · intro j _ hjk
      have hhom : valHom (mulSegreHom F n d i
          (DirectSum.decompose 𝒜 q j : MvPolynomial (DegMon n d) F)) ∈ ℬ (2 * j) :=
        (mem_homogeneousSubmodule (2 * j) _).mpr <|
          isHomogeneous_mulSegreHom_of_isHomogeneous (F := F) (n := n) (d := d) (i := i)
            ((mem_homogeneousSubmodule j _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 q j)))
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne ℬ hhom (by omega)
    · exact fun hnot ↦ False.elim (hnot hk)
  · have hzero : (DirectSum.decompose 𝒜 q k : MvPolynomial (DegMon n d) F) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
    change mulSegreHom F n d i (DirectSum.decompose 𝒜 q k : MvPolynomial (DegMon n d) F) = 0
    rw [hzero, map_zero]

private lemma ker_mulSegreHom_ne_top (F : Type*) [Field F] (n d i : ℕ) :
    RingHom.ker (mulSegreHom F n d i).toRingHom ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (DegMon n d) F) ∈ RingHom.ker (mulSegreHom F n d i).toRingHom := by
    rw [htop]
    exact Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private lemma coeff_mul_eq_sum_degMon {F : Type*} [Field F] {n d i : ℕ}
    {g h : MvPolynomial (Fin (n + 1)) F}
    (hg : g.IsHomogeneous i) (hh : h.IsHomogeneous (d - i)) (s : DegMon n d) :
    let _ := fintypeDegMon n i
    let _ := fintypeDegMon n (d - i)
    (g * h).coeff s.1 =
      ∑ p : DegMon n i × DegMon n (d - i),
        if p.1.1 + p.2.1 = s.1 then g.coeff p.1.1 * h.coeff p.2.1 else 0 := by
  let _ := fintypeDegMon n i
  let _ := fintypeDegMon n (d - i)
  have hg_sum := sum_monomial_coeff_eq hg
  have hh_sum := sum_monomial_coeff_eq hh
  dsimp only
  conv_lhs => rw [← hg_sum, ← hh_sum]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [monomial_mul_monomial, coeff_monomial]

private lemma coeff_mul_mem_zeroLocus_ker_mulSegreHom {F : Type*} [Field F] {n d i : ℕ}
    {g h : MvPolynomial (Fin (n + 1)) F}
    (hg : g.IsHomogeneous i) (hh : h.IsHomogeneous (d - i)) :
    (fun s : DegMon n d ↦ (g * h).coeff s.1) ∈
      zeroLocus F (RingHom.ker (mulSegreHom F n d i).toRingHom) := by
  let _ := fintypeDegMon n i
  let _ := fintypeDegMon n (d - i)
  let v : DegMon n i ⊕ DegMon n (d - i) → F :=
    Sum.elim (fun a ↦ g.coeff a.1) (fun b ↦ h.coeff b.1)
  have hcomp : MvPolynomial.aeval (fun s : DegMon n d ↦ (g * h).coeff s.1) =
      (MvPolynomial.aeval v).comp
        ((segreSubalgebra F (DegMon n i) (DegMon n (d - i))).val.comp (mulSegreHom F n d i)) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [aeval_X, AlgHom.comp_apply, Subalgebra.coe_val]
    rw [mulSegreHom_X_val, map_sum, coeff_mul_eq_sum_degMon hg hh]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [segreGen_def, v]
  intro q hq
  rw [RingHom.mem_ker] at hq
  have hq' : mulSegreHom F n d i q = 0 := hq
  have h1 := congrArg (fun φ ↦ φ q) hcomp
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h1
  rw [h1, hq', ZeroMemClass.coe_zero, map_zero]

end SegreReducibleLocus

/-! ### 2. Parts (a), (b), (c), and (d) of `\label{prop:irreducible}` -/

section AlgClosedLinearSystems

/-- **Part (a) of `\label{prop:irreducible}` (valid over any field `F`).** For `d ≥ 2`, letting
`r = (n + d - 1).choose n`, there exists an `(r - 1)`-dimensional projective `F`-linear system
(`finrank F L.submodule = r`) of degree-`d` hypersurfaces in `ℙⁿ(F)` whose every `F`-member is
reducible over `F`. -/
theorem prop_irreducible_a (F : Type*) [Field F] {n d : ℕ} (hd : 2 ≤ d) :
    ∃ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L.submodule = (n + d - 1).choose n ∧
      ∀ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) :=
  thm_irreducible_a F hd

/-- **Part (b) of `\label{prop:irreducible}`.** For `n, d ≥ 2` and an algebraically closed field
`F`, every projective `F`-linear system `L` of degree-`d` hypersurfaces in `ℙⁿ(F)` of projective
dimension at least `r = (n + d - 1).choose n` (`r < finrank F L.submodule`) contains an `F`-member
that is irreducible over `F`. -/
theorem prop_irreducible_b {F : Type*} [Field F] [IsAlgClosed F] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d)
    (L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d))
    (hdim : (n + d - 1).choose n < Module.finrank F L.submodule) :
    ∃ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) :=
  exists_irreducible_rep_mem_subspace_of_choose_lt_finrank hn hd hdim

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Part (c) of `\label{prop:irreducible}`.** For `n, d ≥ 2` and an algebraically closed field
`F`, letting `m = (n + d).choose n` and `r = (n + d - 1).choose n`, there exists an
`(m - r - n - 1)`-dimensional projective `F`-linear system `L_irr`
(`finrank F L_irr.submodule = m - r - n`) of degree-`d` hypersurfaces in `ℙⁿ(F)` whose every
`F`-member is irreducible over `F`. -/
theorem prop_irreducible_c (F : Type*) [Field F] [IsAlgClosed F] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L.submodule = (n + d).choose n - (n + d - 1).choose n - n ∧
      ∀ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  let _ := fintypeDegMon n d
  let ι := Finset.Icc 1 (d / 2)
  let P : ι → Ideal (MvPolynomial (DegMon n d) F) :=
    fun i ↦ RingHom.ker (mulSegreHom F n d i.1).toRingHom
  let r : ℕ := (n + d - 1).choose n
  let m : ℕ := (n + d).choose n
  have hPhom : ∀ i : ι, (P i).IsHomogeneous (homogeneousSubmodule (DegMon n d) F) :=
    fun i ↦ isHomogeneous_ker_mulSegreHom F n d i.1
  have hPne : ∀ i : ι, P i ≠ ⊤ := fun i ↦ ker_mulSegreHom_ne_top F n d i.1
  have hPdim : ∀ i : ι, ringKrullDim (MvPolynomial (DegMon n d) F ⧸ P i) ≤ (r + n : ℕ) := by
    intro i
    let _ := fintypeDegMon n i.1
    let _ := fintypeDegMon n (d - i.1)
    have _ : Nonempty (DegMon n i.1) := nonempty_degMon n i.1
    have _ : Nonempty (DegMon n (d - i.1)) := nonempty_degMon n (d - i.1)
    have hbound := ringKrullDim_quotient_ker_le_of_segreSubalgebra (mulSegreHom F n d i.1)
    rw [natCard_degMon, natCard_degMon] at hbound
    have hi_mem := Finset.mem_Icc.mp i.2
    have hle_nat : (n + i.1).choose n + (n + (d - i.1)).choose n - 1 ≤ r + n := by
      have h1 := sum_choose_le_one_add_pred (d := d) hn hi_mem.1 (by omega)
      have h2 : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
      dsimp only [r]
      omega
    exact hbound.trans (by exact_mod_cast hle_nat)
  obtain ⟨W₀, hW₀_dim, hW₀_avoid⟩ :=
    exists_submodule_disjoint_zeroLocus (K := F) (μ := DegMon n d) (ι := ι) P hPhom hPne hPdim
  let e := homogCoordEquiv F n d
  let W₁ : Submodule F (homogeneousSubmodule (Fin (n + 1)) F d) := W₀.map e.symm.toLinearMap
  have hW₁_dim : Module.finrank F W₁ = Module.finrank F W₀ :=
    LinearEquiv.finrank_map_eq e.symm W₀
  have hcard_mu : Fintype.card (DegMon n d) = m := card_degMon n d
  have hle_W₁ : m - r - n ≤ Module.finrank F W₁ := by
    rw [hW₁_dim]
    rw [hcard_mu] at hW₀_dim
    dsimp only [m, r] at hW₀_dim ⊢
    omega
  obtain ⟨W_irr, hW_le, hW_dim⟩ := exists_submodule_le_finrank_eq hle_W₁
  refine ⟨W_irr.projectivization, ?_, fun p hp ↦ ?_⟩
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact hW_dim
  · have hpW₁ : p.rep ∈ W₁ := by
      have hp' := hp
      rw [← p.mk_rep, Submodule.mk_mem_projectivization_iff] at hp'
      exact hW_le hp'
    have hpW₀ : e p.rep ∈ W₀ := by
      rcases Submodule.mem_map.mp hpW₁ with ⟨x, hx, hxe⟩
      simpa [← hxe] using hx
    have hp_ne : (p.rep : MvPolynomial (Fin (n + 1)) F) ≠ 0 := fun h0 ↦
      p.rep_ne_zero (Subtype.ext h0)
    have hep_ne : e p.rep ≠ 0 := fun h0 ↦ p.rep_ne_zero (e.injective (by simpa using h0))
    rw [p.rep.2.irreducible_iff_not_exists_mul hp_ne (by omega)]
    rintro ⟨d₁, d₂, hd₁, hd₂, hsum, g, h, hg, hh, hmul⟩
    have hswap : ∃ i ∈ Finset.Icc 1 (d / 2),
        ∃ g' h' : MvPolynomial (Fin (n + 1)) F,
          g'.IsHomogeneous i ∧ h'.IsHomogeneous (d - i) ∧
          (p.rep : MvPolynomial (Fin (n + 1)) F) = g' * h' := by
      by_cases hle : d₁ ≤ d₂
      · exact ⟨d₁, Finset.mem_Icc.mpr ⟨hd₁, by omega⟩, g, h, hg,
          (show d₂ = d - d₁ by omega) ▸ hh, hmul⟩
      · exact ⟨d₂, Finset.mem_Icc.mpr ⟨hd₂, by omega⟩, h, g, hh,
          (show d₁ = d - d₂ by omega) ▸ hg, by rw [hmul, mul_comm]⟩
    obtain ⟨i, hi, g', h', hg', hh', hmul'⟩ := hswap
    have hmem : e p.rep ∈ zeroLocus F (P ⟨i, hi⟩) := by
      have heq : e p.rep = fun s : DegMon n d ↦ (g' * h').coeff s.1 := by
        ext s
        simp [e, homogCoordEquiv, hmul']
      rw [heq]
      exact coeff_mul_mem_zeroLocus_ker_mulSegreHom hg' hh'
    exact hW₀_avoid ⟨i, hi⟩ (e p.rep) hpW₀ hep_ne hmem

/-- **Part (d) of `\label{prop:irreducible}`.** For `n, d ≥ 2` and an algebraically closed field
`F`, letting `m = (n + d).choose n` and `r = (n + d - 1).choose n`, every projective `F`-linear
system `L` of degree-`d` hypersurfaces in `ℙⁿ(F)` of projective dimension at least `m - r - n`
(`m - r - n < finrank F L.submodule`) contains a reducible `F`-member. -/
theorem prop_irreducible_d {F : Type*} [Field F] [IsAlgClosed F] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d)
    (L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d))
    (hdim : (n + d).choose n - (n + d - 1).choose n - n < Module.finrank F L.submodule) :
    ∃ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  let _ := fintypeDegMon n 1
  let _ := fintypeDegMon n (d - 1)
  have _ : Nonempty (DegMon n 1) := nonempty_degMon n 1
  have _ : Nonempty (DegMon n (d - 1)) := nonempty_degMon n (d - 1)
  let V := homogeneousSubmodule (Fin (n + 1)) F d
  let W := L.submodule
  let m : ℕ := (n + d).choose n
  let r : ℕ := (n + d - 1).choose n
  have hfinV : Module.finrank F V = m := finrank_homogeneousSubmodule_fin_succ F n d
  have hquot_add := Submodule.finrank_quotient_add_finrank W
  let k : ℕ := Module.finrank F (V ⧸ W)
  have hW_le_m : Module.finrank F W ≤ m := by rw [← hfinV]; exact Submodule.finrank_le W
  have hrn_lt : r + n < m := choose_pred_add_n_lt_choose hn hd
  have hk_lt : k < Nat.card (DegMon n 1) + Nat.card (DegMon n (d - 1)) - 1 := by
    rw [natCard_degMon, natCard_degMon]
    have h1 : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
    have h2 : (n + (d - 1)).choose n = r := by dsimp only [r]; congr 1; omega
    rw [h1, h2]
    dsimp only [k, m, r, V, W] at hfinV hquot_add hW_le_m hrn_lt ⊢
    omega
  let eQ : (V ⧸ W) ≃ₗ[F] (Fin k → F) :=
    (Module.finBasis F (V ⧸ W)).equivFun
  let Ψ : V →ₗ[F] (Fin k → F) := eQ.toLinearMap.comp W.mkQ
  have hmem_W_iff : ∀ f : V, f ∈ W ↔ Ψ f = 0 := fun f ↦ by
    change f ∈ W ↔ eQ (W.mkQ f) = 0
    rw [map_eq_zero_iff eQ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let monV : DegMon n 1 × DegMon n (d - 1) → V := fun p ↦
    ⟨monomial (p.1.1 + p.2.1) 1,
      (mem_homogeneousSubmodule d _).mpr <|
        isHomogeneous_monomial 1 (by
          rw [map_add, p.1.2, p.2.2]
          omega)⟩
  let ℓ : Fin k → MvPolynomial (DegMon n 1 × DegMon n (d - 1)) F := fun t ↦
    ∑ p : DegMon n 1 × DegMon n (d - 1), C (Ψ (monV p) t) * X p
  have hℓ : ∀ t, (ℓ t).IsHomogeneous 1 := fun t ↦
    IsHomogeneous.sum Finset.univ _ 1 fun p _ ↦ by
      simpa using (isHomogeneous_C _ (Ψ (monV p) t)).mul (isHomogeneous_X F p)
  obtain ⟨a, b, ha0, hb0, hvan⟩ :=
    exists_segre_eval_eq_zero_of_lt (K := F) hk_lt hℓ
  let g := (homogCoordEquiv F n 1).symm a
  let h := (homogCoordEquiv F n (d - 1)).symm b
  have hg_ne : (g : MvPolynomial (Fin (n + 1)) F) ≠ 0 := by
    intro h0
    have hg0 : g = 0 := Subtype.ext h0
    exact ha0 ((homogCoordEquiv F n 1).symm.injective (by simpa [g] using hg0))
  have hh_ne : (h : MvPolynomial (Fin (n + 1)) F) ≠ 0 := by
    intro h0
    have hh0 : h = 0 := Subtype.ext h0
    exact hb0 ((homogCoordEquiv F n (d - 1)).symm.injective (by simpa [h] using hh0))
  let f : V :=
    ⟨(g : MvPolynomial (Fin (n + 1)) F) * h,
      (mem_homogeneousSubmodule d _).mpr <| by
        simpa [show 1 + (d - 1) = d by omega] using g.2.mul h.2⟩
  have hf_ne : f ≠ 0 := fun h0 ↦
    mul_ne_zero hg_ne hh_ne (congrArg Subtype.val h0)
  have hf_sum : f = ∑ p : DegMon n 1 × DegMon n (d - 1), (a p.1 * b p.2) • monV p := by
    apply Subtype.ext
    change (g : MvPolynomial (Fin (n + 1)) F) * h =
      V.subtype (∑ p : DegMon n 1 × DegMon n (d - 1), (a p.1 * b p.2) • monV p)
    rw [map_sum]
    have hg_def : (g : MvPolynomial (Fin (n + 1)) F) = ∑ u : DegMon n 1, monomial u.1 (a u) := rfl
    have hh_def : (h : MvPolynomial (Fin (n + 1)) F) =
        ∑ v : DegMon n (d - 1), monomial v.1 (b v) := rfl
    rw [hg_def, hh_def, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [monV, smul_monomial]
  have hfW : f ∈ W := by
    rw [hmem_W_iff]
    ext t
    rw [hf_sum, map_sum, Finset.sum_apply]
    have heval := hvan t
    simp only [ℓ, map_sum, map_mul, eval_C, eval_X] at heval
    simpa [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using heval
  let p := Projectivization.mk F f hf_ne
  have hpL : p ∈ L := (Projectivization.Subspace.mem_submodule_iff L hf_ne).mp hfW
  have hf_red : ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) F) := by
    rw [f.2.irreducible_iff_not_exists_mul (Subtype.coe_injective.ne hf_ne) (by omega), not_not]
    exact ⟨1, d - 1, le_rfl, by omega, by omega, g.1, h.1, g.2, h.2, rfl⟩
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F f hf_ne
  have hrep_eq : (p.rep : MvPolynomial (Fin (n + 1)) F) = C (u : F) * f.1 := by
    have h1 := congrArg (Subtype.val : V → MvPolynomial (Fin (n + 1)) F) hu.symm
    simpa [p, Units.smul_def, SetLike.val_smul, smul_eq_C_mul] using h1
  refine ⟨p, hpL, fun hirr ↦ hf_red ?_⟩
  rw [hrep_eq] at hirr
  have huC : IsUnit (C (u : F) : MvPolynomial (Fin (n + 1)) F) := u.isUnit.map C
  let w := huC.unit⁻¹
  have hassoc : Associated (C (u : F) * f.1) f.1 := by
    refine ⟨w, ?_⟩
    calc (C (u : F) * f.1) * (w : MvPolynomial (Fin (n + 1)) F)
        = ((huC.unit : MvPolynomial (Fin (n + 1)) F) * (w : MvPolynomial (Fin (n + 1)) F)) *
            f.1 := by rw [huC.unit_spec]; ring
      _ = 1 * f.1 := by simp [w]
      _ = f.1 := one_mul _
  exact hassoc.irreducible hirr

/-- **Unified `\label{prop:irreducible}`.** Let `n, d ≥ 2`, `m = (n + d).choose n`,
`r = (n + d - 1).choose n`, and `F` be an algebraically closed field. Then:
(a) there exists an `(r - 1)`-dimensional `F`-linear system whose every `F`-member is reducible;
(b) every `F`-linear system of projective dimension at least `r` has an irreducible `F`-member;
(c) there exists an `(m - r - n - 1)`-dimensional `F`-linear system whose every `F`-member is
irreducible; and
(d) every `F`-linear system of projective dimension at least `m - r - n` has a reducible
`F`-member. -/
theorem prop_irreducible (F : Type*) [Field F] [IsAlgClosed F] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) :
    let m : ℕ := (n + d).choose n
    let r : ℕ := (n + d - 1).choose n
    (∃ L_red : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L_red.submodule = r ∧
      ∀ p ∈ L_red, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∀ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      r < Module.finrank F L.submodule →
      ∃ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∃ L_irr : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L_irr.submodule = m - r - n ∧
      ∀ p ∈ L_irr, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∀ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      m - r - n < Module.finrank F L.submodule →
      ∃ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) :=
  ⟨prop_irreducible_a F hd, prop_irreducible_b hn hd,
    prop_irreducible_c F hn hd, prop_irreducible_d hn hd⟩

end AlgClosedLinearSystems

/-! ### 3. Harmlessness Remark (`\label{rem.harmless}`) and Non-Vacuity Witness -/

section RemarkAndWitness

/-- **First part of `\label{rem.harmless}`:** over any field `F`, every nonzero degree-`1`
homogeneous polynomial in `n + 1` variables is irreducible. -/
theorem rem_harmless_deg_one {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous 1) (hf0 : f ≠ 0) :
    Irreducible f :=
  irreducible_of_isHomogeneous_one hf hf0

/-- **Second part of `\label{rem.harmless}`:** over an algebraically closed field `F`, every
homogeneous polynomial of degree `d ≥ 2` in `2` variables (hypersurface in `ℙ¹(F)`) is reducible. -/
theorem rem_harmless_dim_one {F : Type*} [Field F] [IsAlgClosed F] {d : ℕ}
    {f : MvPolynomial (Fin 2) F} (hf : f.IsHomogeneous d) (hd : 2 ≤ d) :
    ¬ Irreducible f :=
  not_irreducible_of_isAlgClosed_fin_two hf hd

/-- Concrete intended-domain non-vacuity witness for `prop_irreducible`: for plane conics
`(n, d) = (2, 2)` over `AlgebraicClosure ℚ` (`m = 6`, `r = 3`, `m - r - n = 1`), there exist a
`2`-dimensional reducible linear system (`finrank = 3`) and a `0`-dimensional irreducible linear
system (`finrank = 1`), while every pencil (`finrank ≥ 2`) contains a reducible conic. -/
theorem prop_irreducible_algClosure_rat_witness :
    (∃ L_red : Projectivization.Subspace (AlgebraicClosure ℚ)
        (homogeneousSubmodule (Fin 3) (AlgebraicClosure ℚ) 2),
      Module.finrank (AlgebraicClosure ℚ) L_red.submodule = 3 ∧
      ∀ p ∈ L_red, ¬ Irreducible (p.rep : MvPolynomial (Fin 3) (AlgebraicClosure ℚ))) ∧
    (∃ L_irr : Projectivization.Subspace (AlgebraicClosure ℚ)
        (homogeneousSubmodule (Fin 3) (AlgebraicClosure ℚ) 2),
      Module.finrank (AlgebraicClosure ℚ) L_irr.submodule = 1 ∧
      ∀ p ∈ L_irr, Irreducible (p.rep : MvPolynomial (Fin 3) (AlgebraicClosure ℚ))) ∧
    (∀ L : Projectivization.Subspace (AlgebraicClosure ℚ)
        (homogeneousSubmodule (Fin 3) (AlgebraicClosure ℚ) 2),
      1 < Module.finrank (AlgebraicClosure ℚ) L.submodule →
      ∃ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin 3) (AlgebraicClosure ℚ))) := by
  obtain ⟨ha, -, hc, hd⟩ := prop_irreducible (AlgebraicClosure ℚ) (n := 2) (d := 2) le_rfl le_rfl
  have hr : (2 + 2 - 1).choose 2 = 3 := by decide
  have hsub : (2 + 2).choose 2 - (2 + 2 - 1).choose 2 - 2 = 1 := by decide
  rw [hr] at ha
  rw [hsub] at hc hd
  exact ⟨ha, hc, hd⟩

end RemarkAndWitness

end Papers.arxiv_2310_10361
