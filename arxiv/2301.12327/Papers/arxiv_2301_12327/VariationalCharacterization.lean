/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Generalized Ordinal Nash Games: Variational Approach", arXiv:2301.12327,
   https://arxiv.org/abs/2301.12327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12327/README.md.
-/
module

public import Papers.arxiv_2301_12327.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Sufficient and Necessary Quasivariational Conditions for Generalized Ordinal Nash Equilibria

This module formalizes Subsection 3.1 (*Sufficient and Necessary Conditions*) of Bueno, Cotrina,
and García, *Generalized Ordinal Nash Games: Variational Approach* (`arXiv:2301.12327`):

1. **Theorem 3.1**: If $K_\nu$ is nonempty-valued and $U_\nu^s(x)$ is open for
   every player $\nu \in \iota$ and joint profile $x$, then every solution
   $\hat{x} \in \mathrm{SVIP}(N_0, K)$ of the Stampacchia quasivariational inequality associated to
   $N_0(x) = \prod_{\nu \in \iota} (N_\nu(x) \setminus \{0_\nu\})$ is a generalized ordinal Nash
   equilibrium (`isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap`).
2. **Finite-dimensional convex separation**: Any two nonempty disjoint convex subsets $A, B$ of a
   finite-dimensional real inner product space $V$ are separated by a nonzero vector $v \neq 0$
   with $\langle v, a - b \rangle \ge 0$ for all $a \in A$ and $b \in B$
   (`exists_ne_zero_inner_nonneg_sub_of_disjoint`).
3. **Theorem 3.2**: Conversely, if for every player $\nu \in \iota$, $K_\nu$ has
   nonempty closed convex values, $U_\nu^s(x)$ is convex, and $x^\nu \in \mathrm{cl}(U_\nu^s(x))$
   for all $x$, then every generalized ordinal Nash equilibrium $\hat{x}$ solves
   $\mathrm{SVIP}(N_0, K)$
   (`mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium`).
4. **Example 3.3**: A two-player game on $[-1, 1] \times [-1, 1]$ with preference relation
   $(a, b) \succeq_\nu (x, y) \iff (a, b) = (x, y) = (0, 0)$ demonstrating that condition 3
   ($x^\nu \in \mathrm{cl}(U_\nu^s(x))$) cannot be dropped from Theorem 3.2: $(0, 0)$ is a pure
   Nash equilibrium satisfying conditions 1 and 2, yet $U_\nu^s(0, 0) = \emptyset$ and
   $(0, 0) \notin \mathrm{SVIP}(N_0, K)$.

## Main declarations

- `Papers.arxiv_2301_12327.isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap`:
  Theorem 3.1 (sufficient condition for generalized ordinal Nash equilibria via $\mathrm{SVIP}$).
- `Papers.arxiv_2301_12327.exists_ne_zero_inner_nonneg_sub_of_disjoint`: hyperplane separation
  for nonempty disjoint convex sets in finite-dimensional real inner product spaces.
- `Papers.arxiv_2301_12327.mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium`:
  Theorem 3.2 (necessary condition for generalized ordinal Nash equilibria via $\mathrm{SVIP}$).
- `Papers.arxiv_2301_12327.example3_3_pref`, `Papers.arxiv_2301_12327.example3_3_K`,
  `Papers.arxiv_2301_12327.example3_3_isOrdinalNashEquilibrium`,
  `Papers.arxiv_2301_12327.example3_3_not_mem_svip`: Example 3.3 sharpness witness for
  Theorem 3.2.

## Source correspondence

- `main.tex`, Theorem 3.1 (`\label{T1}`, lines 164–185):
  `isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap`.
- `main.tex`, Theorem 3.2 (`\label{T2}`, lines 188–213):
  `mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium`.
- `main.tex`, Example 3.3 (lines 217–232):
  `example3_3_pref`, `example3_3_X`, `example3_3_K`,
  `example3_3_strictUpperContour_eq_empty`, `example3_3_isOrdinalNashEquilibrium`,
  `example3_3_isGeneralizedOrdinalNashEquilibrium`, and `example3_3_not_mem_svip`.

## Formalization Notes

None for Subsection 3.1.
-/

public section

namespace Papers.arxiv_2301_12327

section Theorem3_1

/-- **Theorem 3.1**: Assume that for each player $\nu \in \iota$, $K_\nu$ is
nonempty-valued and $U_\nu^s(x)$ is open for all $x$. If $\hat{x} \in \mathrm{SVIP}(N_0, K)$,
where $N_0(x) = \prod_{\nu \in \iota} (N_\nu(x) \setminus \{0_\nu\})$, then $\hat{x}$ is a
generalized ordinal Nash equilibrium. -/
theorem isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    {K : ∀ ν, RivalProfile E ν → Set (E ν)}
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    (_hK_ne : ∀ ν (w : RivalProfile E ν), (K ν w).Nonempty)
    (hU_open : ∀ ν (x : PiLp 2 E), IsOpen (strictUpperContour pref ν x))
    {xHat : PiLp 2 E}
    (hx : xHat ∈ svipSet (nonzeroNormalConeMap pref) (jointConstraint K)) :
    IsGeneralizedOrdinalNashEquilibrium K pref xHat := by
  rw [isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour]
  rcases mem_svipSet_iff.mp hx with ⟨hxK, xStar, hxStar_mem, hvi⟩
  refine ⟨hxK, fun ν₀ ↦ Set.disjoint_left.mpr fun x₀ hx₀U hx₀K ↦ ?_⟩
  let y : PiLp 2 E := insertStrategy xHat ν₀ x₀
  have hyK : y ∈ jointConstraint K xHat := by
    intro ν
    by_cases hν : ν = ν₀
    · subst hν
      simpa [y] using hx₀K
    · simpa [y, hν] using hxK ν
  have hnonneg : 0 ≤ inner ℝ xStar (y - xHat) := hvi y hyK
  have hsum : inner ℝ xStar (y - xHat) = inner ℝ (xStar ν₀) (x₀ - xHat ν₀) := by
    rw [PiLp.inner_apply (𝕜 := ℝ)]
    have hy0 : (y - xHat) ν₀ = x₀ - xHat ν₀ := by
      simp [y]
    rw [← hy0]
    refine Finset.sum_eq_single (f := fun ν ↦ inner ℝ (xStar ν) ((y - xHat) ν)) ν₀
      (fun ν _ hν ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ ν₀) hnot)
    have hy_sub : (y - xHat) ν = 0 := by
      simp [y, hν]
    rw [hy_sub, inner_zero_right]
  have hxStar_ν₀ := (mem_nonzeroNormalConeMap_iff.mp hxStar_mem) ν₀
  have hneg : inner ℝ (xStar ν₀) (x₀ - xHat ν₀) < 0 :=
    inner_lt_zero_of_mem_normalCone_of_isOpen (hU_open ν₀ xHat) hxStar_ν₀.1 hxStar_ν₀.2 hx₀U
  linarith

end Theorem3_1

section Separation

open scoped Pointwise

/-- In a finite-dimensional real inner product space $V$, any two nonempty disjoint convex sets
$A$ and $B$ can be separated by a nonzero vector $v \neq 0$ satisfying
$\langle v, a - b \rangle \ge 0$ for all $a \in A$ and $b \in B$. -/
theorem exists_ne_zero_inner_nonneg_sub_of_disjoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A B : Set V} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B) (hdisj : Disjoint A B) :
    ∃ v : V, v ≠ 0 ∧ ∀ a ∈ A, ∀ b ∈ B, 0 ≤ inner ℝ v (a - b) := by
  let C : Set V := A - B
  have hC_ne : C.Nonempty := hA_ne.sub hB_ne
  have hC_conv : Convex ℝ C := hA_conv.sub hB_conv
  have h0_notC : (0 : V) ∉ C := by
    rintro ⟨a, ha, b, hb, hab⟩
    have heq : a = b := sub_eq_zero.mp hab
    exact Set.disjoint_left.mp hdisj ha (heq ▸ hb)
  by_cases hspan : affineSpan ℝ C = ⊤
  · have hC_int : (interior C).Nonempty :=
      hC_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
    have h0_notInt : (0 : V) ∉ interior C := fun h0 ↦ h0_notC (interior_subset h0)
    obtain ⟨f, hf_ne, hf_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hC_conv h0_notInt hC_int
    let v : V := -((InnerProductSpace.toDual ℝ V).symm f)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hf_ne
      have hsymm : (InnerProductSpace.toDual ℝ V).symm f = 0 := neg_eq_zero.mp hv0
      exact (InnerProductSpace.toDual ℝ V).symm.injective (by simp [hsymm])
    refine ⟨v, hv_ne, fun a ha b hb ↦ ?_⟩
    have hfc : f (a - b) ≤ 0 := by
      simpa using hf_le (a - b) (Set.sub_mem_sub ha hb)
    have hinner : inner ℝ v (a - b) = -f (a - b) := by
      simp [v, InnerProductSpace.toDual_symm_apply]
    linarith
  · let S : AffineSubspace ℝ V := affineSpan ℝ C
    have hS_ne : (S : Set V).Nonempty := hC_ne.mono (subset_affineSpan ℝ C)
    by_cases h0S : (0 : V) ∈ (S : Set V)
    · have hdir_ne_top : S.direction ≠ ⊤ := by
        intro htop
        apply hspan
        exact S.direction_eq_top_iff_of_nonempty hS_ne |>.mp htop
      have horth_ne_bot : (S.direction)ᗮ ≠ ⊥ := by
        intro hbot
        apply hdir_ne_top
        exact Submodule.orthogonal_eq_bot_iff.mp hbot
      obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
      refine ⟨v, hv_ne, fun a ha b hb ↦ ?_⟩
      have hab_S : a - b ∈ (S : Set V) := subset_affineSpan ℝ C (Set.sub_mem_sub ha hb)
      have hab_dir : a - b ∈ S.direction := by
        simpa using AffineSubspace.vsub_mem_direction hab_S h0S
      have horth_zero : inner ℝ v (a - b) = 0 :=
        (Submodule.mem_orthogonal' S.direction v).mp hv_orth (a - b) hab_dir
      exact ge_of_eq horth_zero
    · obtain ⟨f, u, hf_lt, hu_lt⟩ :=
        geometric_hahn_banach_closed_point S.convex S.isClosed_of_finiteDimensional h0S
      have hu_neg : u < 0 := by simpa using hu_lt
      obtain ⟨c₀, hc₀⟩ := hC_ne
      have hfc₀ : f c₀ < 0 := lt_trans (hf_lt c₀ (subset_affineSpan ℝ C hc₀)) hu_neg
      have hf_ne : f ≠ 0 := by
        intro hf0
        simp [hf0] at hfc₀
      let v : V := -((InnerProductSpace.toDual ℝ V).symm f)
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hf_ne
        have hsymm : (InnerProductSpace.toDual ℝ V).symm f = 0 := neg_eq_zero.mp hv0
        exact (InnerProductSpace.toDual ℝ V).symm.injective (by simp [hsymm])
      refine ⟨v, hv_ne, fun a ha b hb ↦ ?_⟩
      have hab_S : a - b ∈ (S : Set V) := subset_affineSpan ℝ C (Set.sub_mem_sub ha hb)
      have hfab : f (a - b) ≤ 0 := (lt_trans (hf_lt (a - b) hab_S) hu_neg).le
      have hinner : inner ℝ v (a - b) = -f (a - b) := by
        simp [v, InnerProductSpace.toDual_symm_apply]
      linarith

end Separation

section Theorem3_2

/-- **Theorem 3.2**: Assume that for each player $\nu \in \iota$, $K_\nu$ is
nonempty, closed, and convex valued, $U_\nu^s(x)$ is convex for all $x$, and
$x^\nu \in \mathrm{cl}(U_\nu^s(x))$ for all $x$. If $\hat{x}$ is a generalized ordinal Nash
equilibrium, then $\hat{x} \in \mathrm{SVIP}(N_0, K)$. -/
theorem mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)]
    {K : ∀ ν, RivalProfile E ν → Set (E ν)}
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    (hK_ne : ∀ ν (w : RivalProfile E ν), (K ν w).Nonempty)
    (_hK_closed : ∀ ν (w : RivalProfile E ν), IsClosed (K ν w))
    (hK_conv : ∀ ν (w : RivalProfile E ν), Convex ℝ (K ν w))
    (hU_conv : ∀ ν (x : PiLp 2 E), Convex ℝ (strictUpperContour pref ν x))
    (hx_cl : ∀ ν (x : PiLp 2 E), x ν ∈ closure (strictUpperContour pref ν x))
    {xHat : PiLp 2 E}
    (hgne : IsGeneralizedOrdinalNashEquilibrium K pref xHat) :
    xHat ∈ svipSet (nonzeroNormalConeMap pref) (jointConstraint K) := by
  rw [isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour] at hgne
  rcases hgne with ⟨hxHatK, hdisj⟩
  have hsep : ∀ ν : ι, ∃ xStar_ν : E ν, xStar_ν ≠ 0 ∧
      ∀ z ∈ K ν (rivalOf xHat ν), ∀ y ∈ strictUpperContour pref ν xHat,
        0 ≤ inner ℝ xStar_ν (z - y) := by
    intro ν
    have hU_ne : (strictUpperContour pref ν xHat).Nonempty :=
      closure_nonempty_iff.mp ⟨xHat ν, hx_cl ν xHat⟩
    exact exists_ne_zero_inner_nonneg_sub_of_disjoint
      (hK_ne ν (rivalOf xHat ν)) hU_ne
      (hK_conv ν (rivalOf xHat ν)) (hU_conv ν xHat) (hdisj ν).symm
  choose xStar_coord hxStar_ne hxStar_sep using hsep
  let xStar : PiLp 2 E := WithLp.toLp 2 xStar_coord
  refine ⟨hxHatK, xStar, ?_, ?_⟩
  · intro ν
    refine ⟨fun y hy ↦ ?_, hxStar_ne ν⟩
    have h0 : 0 ≤ inner ℝ (xStar_coord ν) (xHat ν - y) :=
      hxStar_sep ν (xHat ν) (hxHatK ν) y hy
    have hneg : xHat ν - y = -(y - xHat ν) := by abel
    rw [hneg, inner_neg_right] at h0
    have hcoord : xStar ν = xStar_coord ν := rfl
    rw [hcoord]
    linarith
  · intro z hzK
    rw [PiLp.inner_apply (𝕜 := ℝ)]
    refine Finset.sum_nonneg fun ν _ ↦ ?_
    have hcoord : xStar ν = xStar_coord ν := rfl
    rw [hcoord]
    have hcont : Continuous (fun y : E ν ↦ inner ℝ (xStar_coord ν) (z ν - y)) :=
      continuous_const.inner (continuous_const.sub continuous_id)
    have hclosed_pre : IsClosed {y : E ν | 0 ≤ inner ℝ (xStar_coord ν) (z ν - y)} :=
      isClosed_Ici.preimage hcont
    have hsub : strictUpperContour pref ν xHat ⊆
        {y : E ν | 0 ≤ inner ℝ (xStar_coord ν) (z ν - y)} :=
      fun y hy ↦ hxStar_sep ν (z ν) (hzK ν) y hy
    exact closure_minimal hsub hclosed_pre (hx_cl ν xHat)

end Theorem3_2

section Example3_3

/-- Two-player Euclidean strategy space $\mathbb{R} \times \mathbb{R}$ for Example 3.3. -/
abbrev Example3_3Space := PiLp 2 (fun _ : Fin 2 ↦ ℝ)

/-- Preference relation $(a, b) \succeq_\nu (x, y) \iff (a, b) = (x, y) = (0, 0)$ from
Example 3.3. -/
def example3_3_pref (_ν : Fin 2) (p q : Example3_3Space) : Prop :=
  p = 0 ∧ q = 0

/-- Constant strategy sets $X_1 = X_2 = [-1, 1]$ from Example 3.3. -/
def example3_3_X (_ν : Fin 2) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- Constant constraint correspondences $K_1(x) = K_2(x) = [-1, 1]$ from Example 3.3. -/
def example3_3_K (_ν : Fin 2) (_w : RivalProfile (fun _ : Fin 2 ↦ ℝ) _ν) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- In Example 3.3, $U_\nu^s(x, y) = \emptyset$ for every player $\nu \in \{0, 1\}$ and every
$(x, y) \in \mathbb{R}^2$. -/
theorem example3_3_strictUpperContour_eq_empty (ν : Fin 2) (x : Example3_3Space) :
    strictUpperContour example3_3_pref ν x = ∅ := by
  ext y
  simp only [mem_strictUpperContour_iff, strictPref_iff, example3_3_pref, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨hins, hx0⟩, hnot⟩
  exact hnot ⟨hx0, hins⟩

/-- Condition 2 of Theorem 3.2 holds for Example 3.3 ($U_\nu^s(x)$ is empty, hence convex). -/
theorem example3_3_convex_strictUpperContour (ν : Fin 2) (x : Example3_3Space) :
    Convex ℝ (strictUpperContour example3_3_pref ν x) := by
  rw [example3_3_strictUpperContour_eq_empty]
  exact convex_empty

/-- Condition 3 of Theorem 3.2 fails at $\hat{x} = (0, 0)$ in Example 3.3:
$0 \notin \mathrm{cl}(U_\nu^s(0, 0))$. -/
theorem example3_3_not_mem_closure_strictUpperContour (ν : Fin 2) :
    ((0 : Example3_3Space) ν) ∉ closure (strictUpperContour example3_3_pref ν 0) := by
  rw [example3_3_strictUpperContour_eq_empty, closure_empty]
  exact Set.notMem_empty _

/-- In Example 3.3, $\hat{x} = (0, 0)$ is a pure ordinal Nash equilibrium. -/
theorem example3_3_isOrdinalNashEquilibrium :
    IsOrdinalNashEquilibrium example3_3_X example3_3_pref 0 := by
  refine ⟨fun ν ↦ ?_, fun ν y _ hy ↦ ?_⟩
  · simp [example3_3_X]
  · have hyU : y ∈ strictUpperContour example3_3_pref ν 0 := hy
    rw [example3_3_strictUpperContour_eq_empty] at hyU
    exact hyU

/-- In Example 3.3, $\hat{x} = (0, 0)$ is a generalized ordinal Nash equilibrium. -/
theorem example3_3_isGeneralizedOrdinalNashEquilibrium :
    IsGeneralizedOrdinalNashEquilibrium example3_3_K example3_3_pref 0 :=
  example3_3_isOrdinalNashEquilibrium

/-- In Example 3.3, $\hat{x} = (0, 0)$ does not solve $\mathrm{SVIP}(N_0, K)$. -/
theorem example3_3_not_mem_svip :
    (0 : Example3_3Space) ∉
      svipSet (nonzeroNormalConeMap example3_3_pref) (jointConstraint example3_3_K) := by
  rw [mem_svipSet_iff, isStampacchiaQVISol_iff]
  rintro ⟨_, xStar, hxStar_mem, hvi⟩
  have h0 : xStar 0 ≠ 0 := ((mem_nonzeroNormalConeMap_iff.mp hxStar_mem) 0).2
  have h1 : xStar 1 ≠ 0 := ((mem_nonzeroNormalConeMap_iff.mp hxStar_mem) 1).2
  let y : Example3_3Space := WithLp.toLp 2 fun ν : Fin 2 ↦ if xStar ν < 0 then (1 : ℝ) else -1
  have hyK : y ∈ jointConstraint example3_3_K 0 := by
    intro ν
    dsimp [y, example3_3_K]
    split_ifs <;> simp
  have hnonneg : 0 ≤ inner ℝ xStar (y - 0) := hvi y hyK
  rw [sub_zero, PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_two] at hnonneg
  have term0 : inner ℝ (xStar 0) (y 0) < 0 := by
    dsimp [y]
    split_ifs with hlt
    · simp [hlt]
    · have hgt : 0 < xStar 0 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0)
      simp [hgt]
  have term1 : inner ℝ (xStar 1) (y 1) < 0 := by
    dsimp [y]
    split_ifs with hlt
    · simp [hlt]
    · have hgt : 0 < xStar 1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      simp [hgt]
  linarith

end Example3_3

end Papers.arxiv_2301_12327
