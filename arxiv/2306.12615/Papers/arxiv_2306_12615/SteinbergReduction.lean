module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2306_12615.EisensteinTransversals

/-!
# PID Steinberg Column Reduction, Complex Sector Geometry, and the Transversal $Y(\mathfrak{o})$

This module formalizes Section 1 and Lemma 2.8 of Yao Ming Chan, *Wedge product matrices and
orbits of principal congruence subgroups* (`arXiv:2306.12615`,
`main.tex`): general $(n + 1) \times 1$ and $2 \times 1$ Steinberg
column reduction over arbitrary principal ideal domains, the general PID Steinberg transversal
$Y(R) \subseteq \mathrm{SL}_2(R)$ (`steinbergYOver`) with reduction and bottom-row rigidity, the
canonical complex embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$
($\omega \mapsto e^{2\pi i / 3}$) identifying `EisensteinInt.IsSectorRep` with
$0 \le \arg(z) < \pi / 3$, the specialization $Y(\mathfrak{o}) \subseteq
\mathrm{SL}_2(\mathbb{Z}[\omega])$ (`steinbergY`), and the canonical column reduction operator
`steinbergReducer`.

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_sl_mulVec_eq_single_gcd`,
  `Papers.arxiv_2306_12615.Matrix.GeneralLinearGroup.exists_gl_mulVec_eq_single_gcd`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_sl2_mulVec_eq_gcd_zero`: general
  $(n + 1) \times 1$ and $2 \times 1$ PID Steinberg column reduction.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.steinbergYOver`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_steinbergYOver_of_bottom_row`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.steinbergYOver_eq_of_det_bottom_eq_zero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_steinbergYOver_mulVec_eq_gcd_zero`,
  `Matrix.SpecialLinearGroup.existsUnique_steinbergYOver_mulVec_snd_eq_zero`:
  general PID Steinberg transversal $Y(R)$ (Eq. (1.1)), $2 \times 1$ column reduction into $Y(R)$
  (Eq. (1.2)), and bottom-row determinant rigidity (Lemma 2.8).
* `Papers.arxiv_2306_12615.EisensteinInt.toComplex`,
  `Papers.arxiv_2306_12615.EisensteinInt.arg_toComplex_neg_omega_sq`,
  `Papers.arxiv_2306_12615.EisensteinInt.isSectorRep_iff_complex_arg`: complex embedding
  $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$ and complex-argument characterization
  $0 \le \arg(z) < \pi / 3$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.steinbergY`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_steinbergY_of_bottom_row`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.steinbergY_eq_of_det_bottom_eq_zero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.existsUnique_steinbergY_mulVec_snd_eq_zero`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.steinbergReducer`: Eisenstein specialization
  $Y(\mathfrak{o})$, bottom-row determinant rigidity, and unique canonical column reduction.

## Source correspondence

* Section 1 (Eqs. (1.1)–(1.2) & Example 1.1, lines 134–355) ->
  `Matrix.SpecialLinearGroup.exists_sl_mulVec_eq_single_gcd`,
  `Matrix.GeneralLinearGroup.exists_gl_mulVec_eq_single_gcd`,
  `Matrix.SpecialLinearGroup.steinbergYOver`,
  `Matrix.SpecialLinearGroup.exists_steinbergYOver_mulVec_eq_gcd_zero`,
  `Matrix.SpecialLinearGroup.existsUnique_steinbergYOver_mulVec_snd_eq_zero`,
  `EisensteinInt.toComplex`, `EisensteinInt.isSectorRep_iff_complex_arg`,
  `Matrix.SpecialLinearGroup.steinbergY`,
  `Matrix.SpecialLinearGroup.existsUnique_steinbergY_mulVec_snd_eq_zero`,
  `Matrix.SpecialLinearGroup.steinbergReducer`.
* Subsection 2.3 (Lemma 2.8, lines 965–994):
  `Matrix.SpecialLinearGroup.steinbergYOver_eq_of_det_bottom_eq_zero`,
  `Matrix.SpecialLinearGroup.steinbergY_eq_of_det_bottom_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615


namespace Matrix
open _root_.Matrix

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### General PID Steinberg column reduction and the transversal $Y(R)$ -/
/-- **General PID Bézout/Steinberg column reduction.** Over any principal ideal domain $R$, every
$(a, b)^{\mathsf{T}} \in R^2$ can be reduced by $y \in \mathrm{SL}_2(R)$ to $(g, 0)^{\mathsf{T}}$
with $gR = aR + bR$. -/
theorem exists_sl2_mulVec_eq_gcd_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a b : R) :
    ∃ (g : R) (y : SpecialLinearGroup (Fin 2) R),
      Ideal.span {g} = Ideal.span {a, b} ∧
        (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0] := by
  classical
  let I : Ideal R := Ideal.span {a, b}
  let g : R := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span {g} = Ideal.span {a, b} := Ideal.span_singleton_generator I
  by_cases hg : g = 0
  · have ha : a = 0 := by
      simpa using (hg ▸ hg_span ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span ({0} : Set R))
    have hb : b = 0 := by
      simpa using (hg ▸ hg_span ▸ Ideal.subset_span (by simp) : b ∈ Ideal.span ({0} : Set R))
    refine ⟨0, 1, hg ▸ hg_span, ?_⟩
    subst ha hb; funext i; fin_cases i <;> simp
  · obtain ⟨s, hs⟩ : g ∣ a :=
      Ideal.mem_span_singleton.mp (hg_span.symm ▸ Ideal.subset_span (by simp))
    obtain ⟨r₀, hr₀⟩ : g ∣ b :=
      Ideal.mem_span_singleton.mp (hg_span.symm ▸ Ideal.subset_span (by simp))
    let r : R := -r₀
    have hb_eq : b = -g * r := by simp [r, hr₀]
    obtain ⟨p, q, hpq⟩ : ∃ p q : R, p * a + q * b = g :=
      Ideal.mem_span_pair.mp (hg_span ▸ Ideal.mem_span_singleton_self g)
    have hdet : p * s - q * r = 1 := mul_left_cancel₀ hg (by
      calc
        g * (p * s - q * r) = p * a + q * b := by rw [hs, hb_eq]; ring
        _ = g * 1 := by rw [hpq, mul_one])
    refine ⟨g, ⟨Matrix.of ![![p, q], ![r, s]], by simp [det_fin_two, hdet]⟩, hg_span, ?_⟩
    funext i; fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hpq]
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hs, hb_eq]; ring

private theorem sl2_inv_mulVec_eq {R : Type*} [CommRing R]
    (y : SpecialLinearGroup (Fin 2) R) (a b g : R)
    (hy : (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0]) :
    ((y⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![g, 0] = ![a, b] := by
  rw [← hy, mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]

private theorem span_singleton_eq_of_sl2_mulVec {R : Type*} [CommRing R]
    (y : SpecialLinearGroup (Fin 2) R) (a b g : R)
    (hy : (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0]) :
    Ideal.span {g} = Ideal.span {a, b} := by
  have hinv := sl2_inv_mulVec_eq y a b g hy
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    exact ⟨(y : Matrix (Fin 2) (Fin 2) R) 0 0, (y : Matrix (Fin 2) (Fin 2) R) 0 1,
      by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hy 0⟩
  · rw [Ideal.span_le]; rintro t (ht | ht) <;> rw [ht]
    · exact Ideal.mem_span_singleton.mpr
        ⟨((y⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0,
          by simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using (congr_fun hinv 0).symm⟩
    · exact Ideal.mem_span_singleton.mpr
        ⟨((y⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0,
          by simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using (congr_fun hinv 1).symm⟩

section GeneralTransversal

variable {R : Type*} [CommRing R]

/-- **The general Steinberg transversal $Y(R) \subseteq \mathrm{SL}_2(R)$ (Section 1, Eq. (1.1)).**
Given a transversal predicate `IsUnitRep : R → Prop` for $(R \setminus \{0\}) / R^\times$ and a
residue transversal predicate `IsModRep : R → R → Prop` for $R / cR$, `steinbergYOver` consists of
$I_2$ together with all $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(R)$ such
that `IsUnitRep c` and `IsModRep c a`. -/
@[nolint defsWithUnderscore] def steinbergYOver (IsUnitRep : R → Prop) (IsModRep : R → R → Prop) :
    Set (SpecialLinearGroup (Fin 2) R) :=
  {y | y = 1 ∨ (IsUnitRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
    IsModRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0) ((y : Matrix (Fin 2) (Fin 2) R) 0 0))}

/-- Definitional formula for `Matrix.SpecialLinearGroup.steinbergYOver`. -/
theorem steinbergYOver_def (IsUnitRep : R → Prop) (IsModRep : R → R → Prop) :
    steinbergYOver IsUnitRep IsModRep =
      {y : SpecialLinearGroup (Fin 2) R | y = 1 ∨
        (IsUnitRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
          IsModRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0)
            ((y : Matrix (Fin 2) (Fin 2) R) 0 0))} := by rfl

/-- $I_2$ belongs to `steinbergYOver IsUnitRep IsModRep`. -/
theorem one_mem_steinbergYOver (IsUnitRep : R → Prop) (IsModRep : R → R → Prop) :
    (1 : SpecialLinearGroup (Fin 2) R) ∈ steinbergYOver IsUnitRep IsModRep := by
  exact Or.inl rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.steinbergYOver`. -/
@[grind =] theorem mem_steinbergYOver_iff (IsUnitRep : R → Prop)
    (IsModRep : R → R → Prop) (y : SpecialLinearGroup (Fin 2) R) :
    y ∈ steinbergYOver IsUnitRep IsModRep ↔ y = 1 ∨
      (IsUnitRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
        IsModRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0)
          ((y : Matrix (Fin 2) (Fin 2) R) 0 0)) := by rfl

/-- Membership in $Y(R) \setminus \{I_2\}$ via transversal predicates. -/
theorem mem_steinbergYOver_and_ne_one_iff {IsUnitRep : R → Prop} {IsModRep : R → R → Prop}
    (hunit_ne : ∀ {c : R}, IsUnitRep c → c ≠ 0) {y : SpecialLinearGroup (Fin 2) R} :
    y ∈ steinbergYOver IsUnitRep IsModRep ∧ y ≠ 1 ↔
      IsUnitRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
        IsModRep ((y : Matrix (Fin 2) (Fin 2) R) 1 0)
          ((y : Matrix (Fin 2) (Fin 2) R) 0 0) := by
  rw [mem_steinbergYOver_iff]
  refine ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne, fun ⟨hsec, hres⟩ ↦ ⟨Or.inr ⟨hsec, hres⟩, ?_⟩⟩
  rintro rfl; exact hunit_ne hsec rfl

/-- Within `steinbergYOver`, the $(1, 0)$ entry vanishes iff the matrix is $I_2$. -/
theorem entry_one_zero_eq_zero_iff_of_mem_steinbergYOver {IsUnitRep : R → Prop}
    {IsModRep : R → R → Prop} (hunit_ne : ∀ {c : R}, IsUnitRep c → c ≠ 0)
    {y : SpecialLinearGroup (Fin 2) R} (hy : y ∈ steinbergYOver IsUnitRep IsModRep) :
    (y : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ↔ y = 1 :=
  ⟨fun h0 ↦ ((mem_steinbergYOver_iff _ _ _).mp hy).elim id fun ⟨hs, _⟩ ↦
      absurd h0 (hunit_ne hs),
    fun h1 ↦ h1 ▸ rfl⟩

/-- Over any integral domain, nonzero coprime $r, s \in R$ admit a unique top row $(p, q)$ in a
complete residue transversal for $R / rR$ with $p s - q r = 1$. -/
theorem existsUnique_top_row_of_isCoprime_over [IsDomain R] {IsModRep : R → R → Prop}
    {r s : R} (hr : r ≠ 0) (hrs : IsCoprime r s)
    (hmod_ex : ∀ x : R, ∃ a : R, IsModRep r a ∧ r ∣ x - a)
    (hmod_uniq : ∀ {a₁ a₂ : R}, IsModRep r a₁ → IsModRep r a₂ → r ∣ a₁ - a₂ → a₁ = a₂) :
    ∃! pq : R × R, IsModRep r pq.1 ∧ pq.1 * s - pq.2 * r = 1 := by
  rcases hrs with ⟨u, p₀, hup⟩
  obtain ⟨p, hp, v, hv⟩ := hmod_ex p₀
  let q := -u - s * v
  have hpq_det : p * s - q * r = 1 := by
    have hp_eq : p = p₀ - r * v := by linear_combination -hv
    rw [hp_eq]; dsimp [q]; linear_combination hup
  refine ⟨(p, q), ⟨hp, hpq_det⟩, ?_⟩
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hdet₁⟩
  have hcop : IsCoprime r s := ⟨u, p₀, hup⟩
  have hrel : (p₁ - p) * s = (q₁ - q) * r := by linear_combination hdet₁ - hpq_det
  have hp_eq : p₁ = p :=
    hmod_uniq hp₁ hp (hcop.dvd_of_dvd_mul_right ⟨q₁ - q, by linear_combination hrel⟩)
  subst hp_eq
  have hq_eq : q₁ = q := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination -hrel : (q₁ - q) * r = 0)).resolve_right hr)
  exact Prod.ext rfl hq_eq

/-- Every coprime bottom row $(r, s)$ with `IsUnitRep r` extends uniquely to
$Y(R) \setminus \{I_2\}$ given a complete residue transversal for $R / rR$. -/
theorem existsUnique_steinbergYOver_of_bottom_row [IsDomain R] {IsUnitRep : R → Prop}
    {IsModRep : R → R → Prop} (hunit_ne : ∀ {c : R}, IsUnitRep c → c ≠ 0)
    {r s : R} (hr : IsUnitRep r) (hrs : IsCoprime r s)
    (hmod_ex : ∀ x : R, ∃ a : R, IsModRep r a ∧ r ∣ x - a)
    (hmod_uniq : ∀ {a₁ a₂ : R}, IsModRep r a₁ → IsModRep r a₂ → r ∣ a₁ - a₂ → a₁ = a₂) :
    ∃! y : SpecialLinearGroup (Fin 2) R,
      y ∈ steinbergYOver IsUnitRep IsModRep ∧ y ≠ 1 ∧
        (y : Matrix (Fin 2) (Fin 2) R) 1 0 = r ∧
        (y : Matrix (Fin 2) (Fin 2) R) 1 1 = s := by
  obtain ⟨⟨p, q⟩, ⟨hp, hdet⟩, huniq⟩ :=
    existsUnique_top_row_of_isCoprime_over (hunit_ne hr) hrs hmod_ex hmod_uniq
  let y₀ : SpecialLinearGroup (Fin 2) R :=
    ⟨Matrix.of ![![p, q], ![r, s]], by simp [det_fin_two, hdet]⟩
  have hy₀ : y₀ ∈ steinbergYOver IsUnitRep IsModRep ∧ y₀ ≠ 1 :=
    (mem_steinbergYOver_and_ne_one_iff hunit_ne).mpr ⟨hr, hp⟩
  refine ⟨y₀, ⟨hy₀.1, hy₀.2, rfl, rfl⟩, fun y ⟨hy, hy1, hy10, hy11⟩ ↦ ?_⟩
  let M : Matrix (Fin 2) (Fin 2) R := y
  have ⟨_, hy_res⟩ := (mem_steinbergYOver_and_ne_one_iff hunit_ne).mp ⟨hy, hy1⟩
  rw [hy10] at hy_res
  have hy_det : M 0 0 * s - M 0 1 * r = 1 := by
    have hd : M.det = 1 := y.det_coe; rw [det_fin_two] at hd
    have h10 : M 1 0 = r := hy10; have h11 : M 1 1 = s := hy11
    rwa [h10, h11] at hd
  have hpq_eq := huniq (M 0 0, M 0 1) ⟨hy_res, hy_det⟩
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  change M i j = (Matrix.of ![![p, q], ![r, s]] : Matrix (Fin 2) (Fin 2) R) i j
  match i, j with
  | 0, 0 => exact congrArg Prod.fst hpq_eq | 0, 1 => exact congrArg Prod.snd hpq_eq
  | 1, 0 => exact hy10 | 1, 1 => exact hy11

/-- **General bottom-row determinant rigidity on $Y(R) \setminus \{I_2\}$ (Lemma 2.8).** Over any
integral domain $R$ with unique unit-orbit and residue transversals, if
$A, B \in Y(R) \setminus \{I_2\}$ satisfy $A_{1,0} B_{1,1} - B_{1,0} A_{1,1} = 0$, then $A = B$. -/
theorem steinbergYOver_eq_of_det_bottom_eq_zero [IsDomain R] {IsUnitRep : R → Prop}
    {IsModRep : R → R → Prop} (hunit_ne : ∀ {c : R}, IsUnitRep c → c ≠ 0)
    (hunit_uniq : ∀ {c₁ c₂ : R}, IsUnitRep c₁ → IsUnitRep c₂ → Associated c₁ c₂ → c₁ = c₂)
    (hmod_uniq : ∀ {c a₁ a₂ : R}, IsUnitRep c → IsModRep c a₁ → IsModRep c a₂ →
      c ∣ a₁ - a₂ → a₁ = a₂)
    {A B : SpecialLinearGroup (Fin 2) R}
    (hA : A ∈ steinbergYOver IsUnitRep IsModRep) (hA1 : A ≠ 1)
    (hB : B ∈ steinbergYOver IsUnitRep IsModRep) (hB1 : B ≠ 1)
    (hdet : (A : Matrix (Fin 2) (Fin 2) R) 1 0 * (B : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) R) 1 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1 = 0) :
    A = B := by
  let MA : Matrix (Fin 2) (Fin 2) R := A
  let MB : Matrix (Fin 2) (Fin 2) R := B
  obtain ⟨hr, hp⟩ := (mem_steinbergYOver_and_ne_one_iff hunit_ne).mp ⟨hA, hA1⟩
  obtain ⟨hr', hp'⟩ := (mem_steinbergYOver_and_ne_one_iff hunit_ne).mp ⟨hB, hB1⟩
  have hrs : IsCoprime (MA 1 0) (MA 1 1) :=
    ⟨-(MA 0 1), MA 0 0, by have hd : MA.det = 1 := A.det_coe; rw [det_fin_two] at hd
                           linear_combination hd⟩
  have hrs' : IsCoprime (MB 1 0) (MB 1 1) :=
    ⟨-(MB 0 1), MB 0 0, by have hd : MB.det = 1 := B.det_coe; rw [det_fin_two] at hd
                           linear_combination hd⟩
  have heq : MA 1 0 * MB 1 1 = MB 1 0 * MA 1 1 := sub_eq_zero.mp hdet
  have hr_eq : MA 1 0 = MB 1 0 :=
    hunit_uniq hr hr' (associated_of_dvd_dvd (hrs.dvd_of_dvd_mul_right ⟨MB 1 1, heq.symm⟩)
      (hrs'.dvd_of_dvd_mul_right ⟨MA 1 1, heq⟩))
  have hs_eq : MA 1 1 = MB 1 1 :=
    mul_left_cancel₀ (hunit_ne hr) (by linear_combination -heq + hr_eq * MA 1 1)
  have hdetA : MA 0 0 * MA 1 1 - MA 0 1 * MA 1 0 = 1 := by
    have hd : MA.det = 1 := A.det_coe; rwa [det_fin_two] at hd
  have hdetB : MB 0 0 * MA 1 1 - MB 0 1 * MA 1 0 = 1 := by
    have hd : MB.det = 1 := B.det_coe
    rw [det_fin_two] at hd
    rw [hr_eq, hs_eq]
    exact hd
  have hrel : (MA 0 0 - MB 0 0) * MA 1 1 = (MA 0 1 - MB 0 1) * MA 1 0 := by
    linear_combination hdetA - hdetB
  have hp_eq : MA 0 0 = MB 0 0 :=
    hmod_uniq hr hp (by change IsModRep (MA 1 0) (MB 0 0); rw [hr_eq]; exact hp')
      (hrs.dvd_of_dvd_mul_right ⟨MA 0 1 - MB 0 1, by linear_combination hrel⟩)
  have h00 : MA 0 0 - MB 0 0 = 0 := sub_eq_zero.mpr hp_eq
  have hq_eq : MA 0 1 = MB 0 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination -hrel + h00 * MA 1 1 :
      (MA 0 1 - MB 0 1) * MA 1 0 = 0)).resolve_right (hunit_ne hr))
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => exact hp_eq | 0, 1 => exact hq_eq | 1, 0 => exact hr_eq | 1, 1 => exact hs_eq

/-- **General PID Steinberg $2 \times 1$ column reduction into $Y(R)$ (Section 1, Eq. (1.2)).**
Over any principal ideal domain $R$ equipped with a unit-orbit transversal `IsUnitRep` and residue
transversals `IsModRep`, every $(a, b)^{\mathsf{T}} \in R^2$ is reduced by some $y \in Y(R)$ to
$(g, 0)^{\mathsf{T}}$ with $gR = aR + bR$. -/
theorem exists_steinbergYOver_mulVec_eq_gcd_zero [IsDomain R] [IsPrincipalIdealRing R]
    {IsUnitRep : R → Prop} {IsModRep : R → R → Prop}
    (hunit_ex : ∀ {z : R}, z ≠ 0 → ∃ (u : Rˣ) (c : R), IsUnitRep c ∧ z = (u : R) * c)
    (hmod_ex : ∀ {c : R}, IsUnitRep c → ∀ x : R, ∃ a : R, IsModRep c a ∧ c ∣ x - a)
    (a b : R) :
    ∃ (g : R) (y : SpecialLinearGroup (Fin 2) R),
      y ∈ steinbergYOver IsUnitRep IsModRep ∧ Ideal.span {g} = Ideal.span {a, b} ∧
        (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0] := by
  classical
  by_cases hb : b = 0
  · subst hb
    refine ⟨a, 1, one_mem_steinbergYOver _ _, by simp, ?_⟩
    funext i; fin_cases i <;> simp
  · let I : Ideal R := Ideal.span {a, b}
    let d₀ : R := Submodule.IsPrincipal.generator I
    have hd₀_span : Ideal.span {d₀} = Ideal.span {a, b} := Ideal.span_singleton_generator I
    have hd₀_ne : d₀ ≠ 0 := by
      intro hd0
      exact hb (by simpa [hd0] using (hd₀_span ▸ Ideal.subset_span (by simp) :
        b ∈ Ideal.span {d₀}))
    obtain ⟨s₀, hs₀⟩ : d₀ ∣ a :=
      Ideal.mem_span_singleton.mp (hd₀_span.symm ▸ Ideal.subset_span (by simp))
    obtain ⟨b₀, hb₀⟩ : d₀ ∣ b :=
      Ideal.mem_span_singleton.mp (hd₀_span.symm ▸ Ideal.subset_span (by simp))
    have hb₀_ne : -b₀ ≠ 0 := neg_ne_zero.mpr fun h0 ↦ hb (by rw [hb₀, h0, mul_zero])
    obtain ⟨u, r, hr, hb₀_eq⟩ := hunit_ex hb₀_ne
    let g : R := d₀ * (u : R)
    let s : R := (↑u⁻¹ : R) * s₀
    have hgs : a = g * s := by
      dsimp [g, s]; rw [hs₀]
      calc
        d₀ * s₀ = d₀ * ((u : R) * (↑u⁻¹ : R)) * s₀ := by simp
        _ = (d₀ * (u : R)) * ((↑u⁻¹ : R) * s₀) := by ring
    have hgr : b = -g * r := by
      dsimp [g]; rw [hb₀]; linear_combination -d₀ * hb₀_eq
    obtain ⟨x, y_bez, hbez⟩ : ∃ x y_bez : R, x * a + y_bez * b = d₀ :=
      Ideal.mem_span_pair.mp (hd₀_span ▸ Ideal.mem_span_singleton_self d₀)
    have hbez_rs : ((u : R) * x) * s - ((u : R) * y_bez) * r = 1 := by
      apply mul_left_cancel₀ hd₀_ne
      calc
        d₀ * (((u : R) * x) * s - ((u : R) * y_bez) * r)
          = x * (g * s) + y_bez * (-g * r) := by dsimp [g]; ring
        _ = d₀ * 1 := by rw [← hgs, ← hgr, hbez, mul_one]
    obtain ⟨p, hp, v, hv⟩ := hmod_ex hr ((u : R) * x)
    let q : R := (u : R) * y_bez - s * v
    have hdet : p * s - q * r = 1 := by
      have hp_eq : p = (u : R) * x - r * v := by linear_combination -hv
      rw [hp_eq]; dsimp [q]; linear_combination hbez_rs
    let y : SpecialLinearGroup (Fin 2) R :=
      ⟨Matrix.of ![![p, q], ![r, s]], by simp [det_fin_two, hdet]⟩
    have hy : y ∈ steinbergYOver IsUnitRep IsModRep := Or.inr ⟨hr, hp⟩
    have hy00 : (y : Matrix (Fin 2) (Fin 2) R) 0 0 = p := rfl
    have hy01 : (y : Matrix (Fin 2) (Fin 2) R) 0 1 = q := rfl
    have hy10 : (y : Matrix (Fin 2) (Fin 2) R) 1 0 = r := rfl
    have hy11 : (y : Matrix (Fin 2) (Fin 2) R) 1 1 = s := rfl
    have hmul : (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0] := by
      funext i
      match i with
      | 0 =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hy00, hy01]
        rw [hgs, hgr]; linear_combination g * hdet
      | 1 =>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hy10, hy11]
        rw [hgs, hgr]; ring
    exact ⟨g, y, hy, span_singleton_eq_of_sl2_mulVec y a b g hmul, hmul⟩

/-- **Uniqueness of general PID Steinberg reduction into $Y(R)$.** Over any PID $R$ with unique
unit-orbit and residue transversals, for $(a, b) \ne (0, 0)$ there exists a unique $y \in Y(R)$
satisfying $(y (a, b)^{\mathsf{T}})_1 = 0$. -/
theorem existsUnique_steinbergYOver_mulVec_snd_eq_zero [IsDomain R] [IsPrincipalIdealRing R]
    {IsUnitRep : R → Prop} {IsModRep : R → R → Prop}
    (hunit_ne : ∀ {c : R}, IsUnitRep c → c ≠ 0)
    (hunit_ex : ∀ {z : R}, z ≠ 0 → ∃ (u : Rˣ) (c : R), IsUnitRep c ∧ z = (u : R) * c)
    (hunit_uniq : ∀ {c₁ c₂ : R}, IsUnitRep c₁ → IsUnitRep c₂ → Associated c₁ c₂ → c₁ = c₂)
    (hmod_ex : ∀ {c : R}, IsUnitRep c → ∀ x : R, ∃ a : R, IsModRep c a ∧ c ∣ x - a)
    (hmod_uniq : ∀ {c a₁ a₂ : R}, IsUnitRep c → IsModRep c a₁ → IsModRep c a₂ →
      c ∣ a₁ - a₂ → a₁ = a₂)
    {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃! y : SpecialLinearGroup (Fin 2) R,
      y ∈ steinbergYOver IsUnitRep IsModRep ∧
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b]) 1 = 0 := by
  obtain ⟨g, y, hy, hspan, hmul⟩ := exists_steinbergYOver_mulVec_eq_gcd_zero hunit_ex hmod_ex a b
  have hy_snd : ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b]) 1 = 0 := by rw [hmul]; rfl
  refine ⟨y, ⟨hy, hy_snd⟩, fun y' ⟨hy', hy'_snd⟩ ↦ ?_⟩
  let Y : Matrix (Fin 2) (Fin 2) R := y
  let Y' : Matrix (Fin 2) (Fin 2) R := y'
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (by simp)
    have h10 : Y' 1 0 = 0 := (mul_eq_zero.mp
      (by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy'_snd)).resolve_right ha
    have hy0 : Y 1 0 = 0 := (mul_eq_zero.mp
      (by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy_snd)).resolve_right ha
    rw [(entry_one_zero_eq_zero_iff_of_mem_steinbergYOver hunit_ne hy').mp h10,
      (entry_one_zero_eq_zero_iff_of_mem_steinbergYOver hunit_ne hy).mp hy0]
  · have hy1 : y ≠ 1 := by rintro rfl; simp [hb] at hy_snd
    have hy'1 : y' ≠ 1 := by rintro rfl; simp [hb] at hy'_snd
    have hg_ne : g ≠ 0 := by
      intro hg0
      exact hb (by simpa [hg0] using (hspan ▸ Ideal.subset_span (by simp) :
        b ∈ Ideal.span {g}))
    have hinv := sl2_inv_mulVec_eq y a b g hmul
    have ha_eq : a = Y 1 1 * g := by
      have h0 := congr_fun hinv 0
      simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two, mulVec, dotProduct,
        Fin.sum_univ_two] using h0.symm
    have hb_eq : b = -(Y 1 0 * g) := by
      have h1 := congr_fun hinv 1
      simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two, mulVec, dotProduct,
        Fin.sum_univ_two] using h1.symm
    have hy'_eq : Y' 1 0 * a + Y' 1 1 * b = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy'_snd
    refine steinbergYOver_eq_of_det_bottom_eq_zero hunit_ne hunit_uniq hmod_uniq
      hy' hy'1 hy hy1 (mul_right_cancel₀ hg_ne ?_)
    change (Y' 1 0 * Y 1 1 - Y 1 0 * Y' 1 1) * g = 0 * g
    rw [ha_eq, hb_eq] at hy'_eq; linear_combination hy'_eq

end GeneralTransversal

/-- **The Steinberg transversal $Y(\mathfrak{o}) \subseteq \mathrm{SL}_2(\mathbb{Z}[\omega])$.** -/
@[nolint defsWithUnderscore] def steinbergY : Set (SpecialLinearGroup (Fin 2) EisensteinInt) :=
  steinbergYOver EisensteinInt.IsSectorRep EisensteinInt.IsCanonicalResidue
/-- Definitional formula for `Matrix.SpecialLinearGroup.steinbergY`. -/
theorem steinbergY_def : steinbergY =
    {y : SpecialLinearGroup (Fin 2) EisensteinInt | y = 1 ∨
      (EisensteinInt.IsSectorRep ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0) ∧
        EisensteinInt.IsCanonicalResidue ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0)
          ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0))} := by rfl
/-- $I_2$ belongs to `steinbergY`. -/
theorem one_mem_steinbergY : (1 : SpecialLinearGroup (Fin 2) EisensteinInt) ∈ steinbergY :=
  one_mem_steinbergYOver _ _
/-- Membership criterion for `Matrix.SpecialLinearGroup.steinbergY`. -/
@[grind =] theorem mem_steinbergY_iff (y : SpecialLinearGroup (Fin 2) EisensteinInt) :
    y ∈ steinbergY ↔ y = 1 ∨
      (EisensteinInt.IsSectorRep ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0) ∧
        EisensteinInt.IsCanonicalResidue ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0)
          ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0)) := by rfl
/-- Membership in $Y(\mathfrak{o}) \setminus \{I_2\}$ via sector and residue predicates. -/
theorem mem_steinbergY_and_ne_one_iff {y : SpecialLinearGroup (Fin 2) EisensteinInt} :
    y ∈ steinbergY ∧ y ≠ 1 ↔
      EisensteinInt.IsSectorRep ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0) ∧
        EisensteinInt.IsCanonicalResidue ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0)
          ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0) :=
  mem_steinbergYOver_and_ne_one_iff fun h ↦ h.ne_zero
/-- Within `steinbergY`, the $(1, 0)$ entry vanishes iff the matrix is $I_2$. -/
theorem entry_one_zero_eq_zero_iff_of_mem_steinbergY
    {y : SpecialLinearGroup (Fin 2) EisensteinInt} (hy : y ∈ steinbergY) :
    (y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 = 0 ↔ y = 1 :=
  entry_one_zero_eq_zero_iff_of_mem_steinbergYOver (fun h ↦ h.ne_zero) hy
/-- For nonzero coprime $r, s \in \mathbb{Z}[\omega]$, there exists a unique top-row pair $(p, q)$
satisfying `IsCanonicalResidue r p` and $p s - q r = 1$. -/
theorem existsUnique_top_row_of_isCoprime {r s : EisensteinInt} (hr : r ≠ 0)
    (hrs : IsCoprime r s) :
    ∃! pq : EisensteinInt × EisensteinInt,
      EisensteinInt.IsCanonicalResidue r pq.1 ∧ pq.1 * s - pq.2 * r = 1 :=
  existsUnique_top_row_of_isCoprime_over hr hrs
    (fun x ↦ ⟨EisensteinInt.canonicalResidue r x,
      EisensteinInt.isCanonicalResidue_canonicalResidue hr x,
      EisensteinInt.dvd_sub_canonicalResidue hr x⟩)
    (fun h₁ h₂ hdvd ↦ EisensteinInt.eq_of_isCanonicalResidue_of_dvd_sub h₁ h₂ hdvd)
/-- Every coprime bottom row $(r, s)$ with `IsSectorRep r` extends uniquely to an element of
$Y(\mathfrak{o}) \setminus \{I_2\}$. -/
theorem existsUnique_steinbergY_of_bottom_row {r s : EisensteinInt}
    (hr : EisensteinInt.IsSectorRep r) (hrs : IsCoprime r s) :
    ∃! y : SpecialLinearGroup (Fin 2) EisensteinInt,
      y ∈ steinbergY ∧ y ≠ 1 ∧
        (y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 = r ∧
        (y : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 1 = s :=
  existsUnique_steinbergYOver_of_bottom_row (fun h ↦ h.ne_zero) hr hrs
    (fun x ↦ ⟨EisensteinInt.canonicalResidue r x,
      EisensteinInt.isCanonicalResidue_canonicalResidue hr.ne_zero x,
      EisensteinInt.dvd_sub_canonicalResidue hr.ne_zero x⟩)
    (fun h₁ h₂ hdvd ↦ EisensteinInt.eq_of_isCanonicalResidue_of_dvd_sub h₁ h₂ hdvd)
/-- **Bottom-row determinant rigidity on $Y(\mathfrak{o}) \setminus \{I_2\}$.** If
$A, B \in Y(\mathfrak{o}) \setminus \{I_2\}$ satisfy $A_{1,0} B_{1,1} - B_{1,0} A_{1,1} = 0$, then
$A = B$. -/
theorem steinbergY_eq_of_det_bottom_eq_zero
    {A B : SpecialLinearGroup (Fin 2) EisensteinInt}
    (hA : A ∈ steinbergY) (hA1 : A ≠ 1)
    (hB : B ∈ steinbergY) (hB1 : B ≠ 1)
    (hdet : (A : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 *
        (B : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 *
        (A : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 1 = 0) :
    A = B :=
  steinbergYOver_eq_of_det_bottom_eq_zero
    (IsUnitRep := EisensteinInt.IsSectorRep) (IsModRep := EisensteinInt.IsCanonicalResidue)
    (fun h ↦ h.ne_zero)
    (fun h₁ h₂ hass ↦ EisensteinInt.eq_of_isSectorRep_of_associated h₁ h₂ hass)
    (fun _ h₁ h₂ hdvd ↦ EisensteinInt.eq_of_isCanonicalResidue_of_dvd_sub h₁ h₂ hdvd)
    hA hA1 hB hB1 hdet
/-- Canonical swap matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in Y(\mathfrak{o})$. -/
@[expose, nolint defsWithUnderscore] def steinbergSwap : SpecialLinearGroup (Fin 2) EisensteinInt :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [det_fin_two]⟩
/-- Definitional formula for `Matrix.SpecialLinearGroup.steinbergSwap`. -/
theorem steinbergSwap_def :
    (steinbergSwap : Matrix (Fin 2) (Fin 2) EisensteinInt) = Matrix.of ![![0, -1], ![1, 0]] := rfl
/-- `steinbergSwap` belongs to `steinbergY`. -/
theorem steinbergSwap_mem_steinbergY : steinbergSwap ∈ steinbergY := by
  rw [mem_steinbergY_iff]
  exact Or.inr ⟨EisensteinInt.isSectorRep_one, (EisensteinInt.isCanonicalResidue_one_iff 0).mpr rfl⟩
/-- Multiplying $(0, b)^{\mathsf{T}}$ by `steinbergSwap` yields $(-b, 0)^{\mathsf{T}}$. -/
@[simp] theorem steinbergSwap_mulVec_zero_left (b : EisensteinInt) :
    (steinbergSwap : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![0, b] = ![-b, 0] := by
  funext i; fin_cases i <;> simp [steinbergSwap_def, mulVec, dotProduct, Fin.sum_univ_two]
/-- **Canonical Steinberg column reduction over $\mathbb{Z}[\omega]$.** -/
theorem exists_steinbergY_mulVec_eq_gcd_zero (a b : EisensteinInt) :
    ∃ (g : EisensteinInt) (y : SpecialLinearGroup (Fin 2) EisensteinInt),
      y ∈ steinbergY ∧ Ideal.span {g} = Ideal.span {a, b} ∧
        Associated g (EisensteinInt.gcdTwo a b) ∧
        (y : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b] = ![g, 0] := by
  obtain ⟨g, y, hy, hspan, hmul⟩ := exists_steinbergYOver_mulVec_eq_gcd_zero
    (IsUnitRep := EisensteinInt.IsSectorRep) (IsModRep := EisensteinInt.IsCanonicalResidue)
    (fun {z} hz ↦ by
      obtain ⟨⟨u, r⟩, ⟨⟨u', rfl⟩, hr, hzr⟩, _⟩ := EisensteinInt.existsUnique_unit_mul_sectorRep hz
      exact ⟨u', r, hr, hzr⟩)
    (fun {c} hc x ↦ ⟨EisensteinInt.canonicalResidue c x,
      EisensteinInt.isCanonicalResidue_canonicalResidue hc.ne_zero x,
      EisensteinInt.dvd_sub_canonicalResidue hc.ne_zero x⟩)
    a b
  have hassoc : Associated g (EisensteinInt.gcdTwo a b) := by
    rw [← Ideal.span_singleton_eq_span_singleton, hspan, EisensteinInt.span_singleton_gcdTwo]
  exact ⟨g, y, hy, hspan, hassoc, hmul⟩
/-- **Uniqueness of Steinberg reduction over $\mathbb{Z}[\omega]$.** For $(a, b) \ne (0, 0)$, there
exists a unique $y \in Y(\mathfrak{o})$ with $(y (a, b)^{\mathsf{T}})_1 = 0$. -/
theorem existsUnique_steinbergY_mulVec_snd_eq_zero {a b : EisensteinInt}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃! y : SpecialLinearGroup (Fin 2) EisensteinInt,
      y ∈ steinbergY ∧ ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b]) 1 = 0 :=
  existsUnique_steinbergYOver_mulVec_snd_eq_zero
    (IsUnitRep := EisensteinInt.IsSectorRep) (IsModRep := EisensteinInt.IsCanonicalResidue)
    (fun h ↦ h.ne_zero)
    (fun {z} hz ↦ by
      obtain ⟨⟨u, r⟩, ⟨⟨u', rfl⟩, hr, hzr⟩, _⟩ := EisensteinInt.existsUnique_unit_mul_sectorRep hz
      exact ⟨u', r, hr, hzr⟩)
    (fun h₁ h₂ hass ↦ EisensteinInt.eq_of_isSectorRep_of_associated h₁ h₂ hass)
    (fun {c} hc x ↦ ⟨EisensteinInt.canonicalResidue c x,
      EisensteinInt.isCanonicalResidue_canonicalResidue hc.ne_zero x,
      EisensteinInt.dvd_sub_canonicalResidue hc.ne_zero x⟩)
    (fun _ h₁ h₂ hdvd ↦ EisensteinInt.eq_of_isCanonicalResidue_of_dvd_sub h₁ h₂ hdvd)
    hab
/-- Canonical Steinberg reduction operator sending $(a, b) \in \mathbb{Z}[\omega]^2$ to the unique
$y \in Y(\mathfrak{o})$ annihilating $(y (a, b)^{\mathsf{T}})_1$ ($I_2$ at $(0, 0)$). -/
@[nolint defsWithUnderscore] noncomputable def steinbergReducer (a b : EisensteinInt) :
    SpecialLinearGroup (Fin 2) EisensteinInt :=
  if hab : a ≠ 0 ∨ b ≠ 0 then (existsUnique_steinbergY_mulVec_snd_eq_zero hab).choose else 1
/-- `steinbergReducer a b` always belongs to `steinbergY`. -/
theorem steinbergReducer_mem_steinbergY (a b : EisensteinInt) :
    steinbergReducer a b ∈ steinbergY := by
  unfold steinbergReducer; split_ifs with hab
  · exact (existsUnique_steinbergY_mulVec_snd_eq_zero hab).choose_spec.1.1
  · exact one_mem_steinbergY
/-- `steinbergReducer a b` annihilates the second coordinate of $(a, b)^{\mathsf{T}}$. -/
@[simp] theorem steinbergReducer_mulVec_snd (a b : EisensteinInt) :
    ((steinbergReducer a b : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b]) 1 = 0 := by
  unfold steinbergReducer; split_ifs with hab
  · exact (existsUnique_steinbergY_mulVec_snd_eq_zero hab).choose_spec.1.2
  · push Not at hab; simp [hab.1, hab.2]
/-- The top coordinate of `steinbergReducer a b *ᵥ ![a, b]` generates `Ideal.span {a, b}`. -/
theorem span_steinbergReducer_mulVec_fst (a b : EisensteinInt) :
    Ideal.span {((steinbergReducer a b : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b]) 0} =
      Ideal.span {a, b} :=
  span_singleton_eq_of_sl2_mulVec (steinbergReducer a b) a b _
    (by funext i; match i with | 0 => rfl | 1 => exact steinbergReducer_mulVec_snd a b)
/-- The top coordinate of `steinbergReducer a b *ᵥ ![a, b]` is associated to `gcdTwo a b`. -/
theorem associated_steinbergReducer_mulVec_fst (a b : EisensteinInt) :
    Associated (((steinbergReducer a b : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b]) 0)
      (EisensteinInt.gcdTwo a b) := by
  rw [← Ideal.span_singleton_eq_span_singleton, span_steinbergReducer_mulVec_fst,
    EisensteinInt.span_singleton_gcdTwo]
/-- Uniqueness characterization of `steinbergReducer a b` when $a \ne 0 \vee b \ne 0$. -/
theorem eq_steinbergReducer_of_mem_steinbergY {a b : EisensteinInt} (hab : a ≠ 0 ∨ b ≠ 0)
    {y : SpecialLinearGroup (Fin 2) EisensteinInt} (hy : y ∈ steinbergY)
    (hz : ((y : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ ![a, b]) 1 = 0) :
    y = steinbergReducer a b := by
  unfold steinbergReducer; simp only [hab, ↓reduceDIte]
  exact (existsUnique_steinbergY_mulVec_snd_eq_zero hab).choose_spec.2 y ⟨hy, hz⟩
/-- When $b = 0$, `steinbergReducer a 0 = 1`. -/
@[simp] theorem steinbergReducer_zero_right (a : EisensteinInt) : steinbergReducer a 0 = 1 := by
  by_cases ha : a = 0
  · subst ha; unfold steinbergReducer; simp
  · exact (eq_steinbergReducer_of_mem_steinbergY (Or.inl ha) one_mem_steinbergY (by simp)).symm
/-- When $a = 0$ and $b \ne 0$, `steinbergReducer 0 b = steinbergSwap`. -/
theorem steinbergReducer_zero_left {b : EisensteinInt} (hb : b ≠ 0) :
    steinbergReducer 0 b = steinbergSwap :=
  (eq_steinbergReducer_of_mem_steinbergY (Or.inr hb) steinbergSwap_mem_steinbergY (by simp)).symm


end SpecialLinearGroup

end Matrix

namespace Matrix
open _root_.Matrix

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### General $(n + 1) \times 1$ PID Steinberg column reduction -/

section PIDColumnReduction

variable {R : Type*} [CommRing R]

private def liftTailMatrix {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  let e : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.one_add (n + 1)))
  Matrix.reindex e e (Matrix.fromBlocks 1 0 0 M)

private theorem det_liftTailMatrix {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (liftTailMatrix M).det = M.det := by
  rw [liftTailMatrix, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

private def liftTailSL {n : ℕ} (B : SpecialLinearGroup (Fin (n + 1)) R) :
    SpecialLinearGroup (Fin (n + 2)) R :=
  ⟨liftTailMatrix (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R), by
    rw [det_liftTailMatrix, B.det_coe]⟩

private theorem liftTailSL_mulVec {n : ℕ} (B : SpecialLinearGroup (Fin (n + 1)) R)
    (v : Fin (n + 2) → R) :
    (liftTailSL B : Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ v =
      Fin.cases (v 0) ((B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ (v ∘ Fin.succ)) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := B
  let e : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.one_add (n + 1)))
  change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 M) *ᵥ v = Fin.cases (v 0) (M *ᵥ (v ∘ Fin.succ))
  have hv : v ∘ e = Sum.elim (fun _ ↦ v 0) (v ∘ Fin.succ) := by
    ext x
    rcases x with i | j
    · fin_cases i
      exact congrArg v (Fin.ext rfl)
    · exact congrArg v (Fin.ext (Nat.one_add j.1))
  ext k
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hv, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero, zero_add,
    Function.comp_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h0 : e.symm 0 = Sum.inl 0 := e.injective (by apply Fin.ext; simp [e])
    rw [h0]; rfl
  · have hj : e.symm j.succ = Sum.inr j := e.injective (by apply Fin.ext; simp [e])
    rw [hj]; rfl

private def liftTopTwoMatrix {n : ℕ} (Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  Matrix.reindex e e (Matrix.fromBlocks Y 0 0 1)

private theorem det_liftTopTwoMatrix {n : ℕ} (Y : Matrix (Fin 2) (Fin 2) R) :
    (liftTopTwoMatrix (n := n) Y).det = Y.det := by
  rw [liftTopTwoMatrix, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private def liftTopTwoSL {n : ℕ} (y : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup (Fin (n + 2)) R :=
  ⟨liftTopTwoMatrix (y : Matrix (Fin 2) (Fin 2) R), by
    rw [det_liftTopTwoMatrix, y.det_coe]⟩

private theorem liftTopTwoSL_mulVec_pair {n : ℕ} (y : SpecialLinearGroup (Fin 2) R)
    (a b g : R) (hy : (y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0]) :
    (liftTopTwoSL (n := n) y : Matrix (Fin (n + 2)) (Fin (n + 2)) R) *ᵥ
        Fin.cases a (Pi.single 0 b) =
      Pi.single 0 g := by
  classical
  let Y : Matrix (Fin 2) (Fin 2) R := y
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  let w : Fin (n + 2) → R := Fin.cases a (Pi.single 0 b)
  have hy' : Y *ᵥ ![a, b] = ![g, 0] := hy
  change Matrix.reindex e e (Matrix.fromBlocks Y 0 0 1) *ᵥ w = Pi.single 0 g
  have hw : w ∘ e = Sum.elim ![a, b] 0 := by
    ext x
    rcases x with i | j
    · fin_cases i
      · have he0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
        simp [w, he0]
      · have he1 : e (Sum.inl 1) = (0 : Fin (n + 1)).succ := Fin.ext (by simp [e])
        change Fin.cases a (Pi.single (0 : Fin (n + 1)) b) (e (Sum.inl 1)) = b
        rw [he1, Fin.cases_succ, Pi.single_eq_same]
    · have hej : e (Sum.inr j) = j.succ.succ := Fin.ext (by simp [e])
      change Fin.cases a (Pi.single (0 : Fin (n + 1)) b) (e (Sum.inr j)) = (0 : R)
      rw [hej, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  ext k
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hw, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, one_mulVec, add_zero,
    Function.comp_apply, hy']
  rcases hsym : e.symm k with i | j
  · have hk : k = e (Sum.inl i) := by rw [← hsym, Equiv.apply_symm_apply]
    fin_cases i
    · have hk0 : k = 0 := hk.trans (Fin.ext (by simp [e]))
      subst hk0; simp
    · have hk1 : k ≠ 0 := by
        rw [hk]; intro h; have hv := congrArg Fin.val h; simp [e] at hv
      simp [Pi.single_eq_of_ne hk1]
  · have hk : k ≠ 0 := by
      have hkeq : k = e (Sum.inr j) := by rw [← hsym, Equiv.apply_symm_apply]
      rw [hkeq]; intro h; have hv := congrArg Fin.val h; simp [e] at hv
    simp [Pi.single_eq_of_ne hk]

/-- **General $(n + 1) \times 1$ PID Steinberg column reduction in $\mathrm{SL}_{n+1}(R)$.** Over
any principal ideal domain $R$, every column vector $v \in R^{n+1}$ is mapped by some
$A \in \mathrm{SL}_{n+1}(R)$ to $(g, 0, \dots, 0)^{\mathsf{T}}$ where $(g) = (v_0, \dots, v_n)$. -/
theorem exists_sl_mulVec_eq_single_gcd [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (v : Fin (n + 1) → R) :
    ∃ (g : R) (A : SpecialLinearGroup (Fin (n + 1)) R),
      Ideal.span {g} = Ideal.span (Set.range v) ∧
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v = Pi.single 0 g := by
  classical
  induction n with
  | zero =>
    refine ⟨v 0, 1, ?_, ?_⟩
    · congr 1; ext x; simp [Fin.exists_fin_one, eq_comm]
    · ext i; fin_cases i; simp
  | succ n ih =>
    obtain ⟨g', B, hspan', hmul'⟩ := ih (v ∘ Fin.succ)
    obtain ⟨g, y, hspan2, hmul2⟩ := exists_sl2_mulVec_eq_gcd_zero (v 0) g'
    refine ⟨g, liftTopTwoSL y * liftTailSL B, ?_, ?_⟩
    · have hrange : Set.range v = insert (v 0) (Set.range (v ∘ Fin.succ)) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Function.comp_apply]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩
          induction i using Fin.cases with
          | zero => exact Or.inl hi.symm
          | succ j => exact Or.inr ⟨j, hi⟩
        · rintro (rfl | ⟨j, rfl⟩); exacts [⟨0, rfl⟩, ⟨j.succ, rfl⟩]
      rw [hspan2, hrange, Ideal.span_insert, Ideal.span_insert, hspan']
    · rw [coe_mul, ← mulVec_mulVec, liftTailSL_mulVec, hmul',
        liftTopTwoSL_mulVec_pair y (v 0) g' g hmul2]

end PIDColumnReduction

end SpecialLinearGroup

namespace GeneralLinearGroup
open _root_.Matrix.GeneralLinearGroup

/-- **General $(n + 1) \times 1$ PID Steinberg column reduction in $\mathrm{GL}_{n+1}(R)$.** Over
any principal ideal domain $R$, every column vector $v \in R^{n+1}$ is mapped by some
$A \in \mathrm{GL}_{n+1}(R)$ to $(g, 0, \dots, 0)^{\mathsf{T}}$ where $(g) = (v_0, \dots, v_n)$. -/
theorem exists_gl_mulVec_eq_single_gcd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    ∃ (g : R) (A : GL (Fin (n + 1)) R),
      Ideal.span {g} = Ideal.span (Set.range v) ∧
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v = Pi.single 0 g := by
  obtain ⟨g, A, hspan, hmul⟩ := SpecialLinearGroup.exists_sl_mulVec_eq_single_gcd v
  exact ⟨g, SpecialLinearGroup.toGL A, hspan, hmul⟩

end GeneralLinearGroup

end Matrix

namespace EisensteinInt
open _root_.EisensteinInt

/-! ### Complex embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$ and sector argument -/

private theorem exp_two_pi_I_div_three_re_im :
    (Complex.exp (2 * ↑Real.pi * Complex.I / 3)).re = -1 / 2 ∧
      (Complex.exp (2 * ↑Real.pi * Complex.I / 3)).im = Real.sqrt 3 / 2 := by
  have harg : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by
    push_cast; ring
  have hangle : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Complex.exp_ofReal_mul_I]
  constructor
  · simp [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · simp [hangle, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Canonical ring homomorphism $\mathbb{Z}[\omega] \to \mathbb{C}$ sending
$\omega \mapsto e^{2\pi i / 3}$, constructed via `QuadraticAlgebra.lift`. -/
@[nolint defsWithUnderscore] noncomputable def toComplex : EisensteinInt →+* ℂ :=
  (QuadraticAlgebra.lift
    ⟨Complex.exp (2 * ↑Real.pi * Complex.I / 3), by
      have harg : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by
        push_cast; ring
      have hangle : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      have hre : (Complex.exp (2 * ↑Real.pi * Complex.I / 3)).re = -1 / 2 := by
        rw [harg, Complex.exp_ofReal_mul_I]
        simp [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      have him : (Complex.exp (2 * ↑Real.pi * Complex.I / 3)).im = Real.sqrt 3 / 2 := by
        rw [harg, Complex.exp_ofReal_mul_I]
        simp [hangle, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, zsmul_eq_mul, Int.cast_neg, Int.cast_one,
          neg_mul, one_mul, Complex.neg_re, Complex.one_re, hre, him]
        nlinarith [hsq3]
      · simp only [Complex.mul_im, Complex.add_im, zsmul_eq_mul, Int.cast_neg, Int.cast_one,
          neg_mul, one_mul, Complex.neg_im, Complex.one_im, hre, him]
        ring⟩).toRingHom

/-- Definitional formula for `EisensteinInt.toComplex`. -/
theorem toComplex_def (z : EisensteinInt) :
    toComplex z = z.re • (1 : ℂ) + z.im • Complex.exp (2 * ↑Real.pi * Complex.I / 3) := by rfl

/-- `EisensteinInt.toComplex` sends $\omega$ to $e^{2\pi i / 3}$. -/
@[simp] theorem toComplex_omega :
    toComplex QuadraticAlgebra.omega = Complex.exp (2 * ↑Real.pi * Complex.I / 3) := by
  simp [toComplex_def]

/-- Real part of `EisensteinInt.toComplex z`: $\mathrm{Re}(a + b\omega) = a - b / 2$. -/
theorem toComplex_re (z : EisensteinInt) :
    (toComplex z).re = z.re - (z.im : ℝ) / 2 := by
  rw [toComplex_def]
  simp [exp_two_pi_I_div_three_re_im.1]
  ring

/-- Imaginary part of `EisensteinInt.toComplex z`:
$\mathrm{Im}(a + b\omega) = \frac{\sqrt{3}}{2}\,b$. -/
theorem toComplex_im (z : EisensteinInt) :
    (toComplex z).im = Real.sqrt 3 / 2 * z.im := by
  rw [toComplex_def]
  simp [exp_two_pi_I_div_three_re_im.2]
  ring

/-- `EisensteinInt.toComplex` is injective on $\mathbb{Z}[\omega]$. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro z w h
  have him_r : (z.im : ℝ) = (w.im : ℝ) := by
    have hi := congrArg Complex.im h
    rw [toComplex_im, toComplex_im] at hi
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    exact mul_left_cancel₀ hpos.ne' hi
  have him : z.im = w.im := Int.cast_injective him_r
  have hre_r : (z.re : ℝ) = (w.re : ℝ) := by
    have hr := congrArg Complex.re h
    rw [toComplex_re, toComplex_re, him_r] at hr
    linarith
  exact QuadraticAlgebra.ext (Int.cast_injective hre_r) him

private theorem norm_sq_toComplex (z : EisensteinInt) :
    ‖toComplex z‖ ^ 2 = (z.re : ℝ) ^ 2 - (z.re : ℝ) * (z.im : ℝ) + (z.im : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, toComplex_re, toComplex_im]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [hsq3]

/-- The boundary unit $-\omega^2 = 1 + \omega$ has complex argument $\pi / 3$, witnessing why it is
excluded from the half-open fundamental sector $0 \le \arg(z) < \pi / 3$. -/
theorem arg_toComplex_neg_omega_sq :
    (toComplex (-(QuadraticAlgebra.omega ^ 2))).arg = Real.pi / 3 := by
  have hval : toComplex (-(QuadraticAlgebra.omega ^ 2)) =
      ↑(Real.cos (Real.pi / 3)) + ↑(Real.sin (Real.pi / 3)) * Complex.I := by
    have hre_z : (-(QuadraticAlgebra.omega ^ 2 : EisensteinInt)).re = 1 := by simp [sq]
    have him_z : (-(QuadraticAlgebra.omega ^ 2 : EisensteinInt)).im = 1 := by simp [sq]
    apply Complex.ext
    · rw [toComplex_re, hre_z, him_z]
      simp [Real.cos_pi_div_three]; norm_num
    · rw [toComplex_im, him_z]
      simp [Real.sin_pi_div_three]
  rw [hval, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_cos_add_sin_mul_I]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **Complex-argument characterization of the canonical Eisenstein sector.** An Eisenstein integer
$z \in \mathbb{Z}[\omega]$ satisfies `IsSectorRep z` (`0 ≤ z.im ∧ z.im < z.re`) if and only if
$z \ne 0$ and $0 \le \arg(\mathrm{toComplex}(z)) < \pi / 3$. -/
theorem isSectorRep_iff_complex_arg (z : EisensteinInt) :
    IsSectorRep z ↔ z ≠ 0 ∧ 0 ≤ (toComplex z).arg ∧ (toComplex z).arg < Real.pi / 3 := by
  rw [isSectorRep_iff]
  let w : ℂ := toComplex z
  have hw_zero_iff : w = 0 ↔ z = 0 :=
    ⟨fun h ↦ toComplex_injective (h.trans (map_zero toComplex).symm),
      fun h ↦ by simp [w, h]⟩
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have harg_nonneg : 0 ≤ w.arg ↔ 0 ≤ z.im := by
    rw [Complex.arg_nonneg_iff, toComplex_im, mul_nonneg_iff_of_pos_left hsqrt_pos]
    exact_mod_cast Iff.rfl
  have hnsq := norm_sq_toComplex z
  refine ⟨fun ⟨him, hlt⟩ ↦ ?_, fun ⟨hz, harg0, harg_lt⟩ ↦ ?_⟩
  · have hz : z ≠ 0 := by rintro rfl; simp at hlt
    have hw : w ≠ 0 := mt hw_zero_iff.mp hz
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have him_r : (0 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast him
    have hlt_r : (z.im : ℝ) < (z.re : ℝ) := by exact_mod_cast hlt
    have harg0 : 0 ≤ w.arg := harg_nonneg.mpr him
    refine ⟨hz, harg0, ?_⟩
    have hw_mem : w.arg ∈ Set.Icc 0 Real.pi := ⟨harg0, Complex.arg_le_pi w⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← Real.strictAntiOn_cos.lt_iff_gt hpi3_mem hw_mem, Real.cos_pi_div_three,
      Complex.cos_arg hw, lt_div_iff₀ hnorm_pos, toComplex_re]
    have hnorm_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith [hnsq]
  · have him : 0 ≤ z.im := harg_nonneg.mp harg0
    refine ⟨him, ?_⟩
    have hw : w ≠ 0 := mt hw_zero_iff.mp hz
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_mem : w.arg ∈ Set.Icc 0 Real.pi := ⟨harg0, Complex.arg_le_pi w⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos : 1 / 2 < w.re / ‖w‖ := by
      rw [← Real.cos_pi_div_three, ← Complex.cos_arg hw]
      exact Real.strictAntiOn_cos hw_mem hpi3_mem harg_lt
    rw [lt_div_iff₀ hnorm_pos, toComplex_re] at hcos
    have him_r : (0 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast him
    have hlt_r : (z.im : ℝ) < (z.re : ℝ) := by nlinarith [hnsq, hcos, hnorm_pos]
    exact_mod_cast hlt_r

end EisensteinInt

end Papers.arxiv_2306_12615

end
