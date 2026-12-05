module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Britten, Michael Kinyon, Kenneth Kunen,
   and J. D. Phillips, "Loops with universal and semi-universal flexibility", arXiv:2312.06061 (v1),
   https://arxiv.org/abs/2312.06061. Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06061.LeftSUF

/-!
# Universally Flexible IP Loops Are Moufang (Section 4)

Section 4 results (`sec:basics`) and `Theorem~\ref{thm:main1}` from
*Loops with universal and semi-universal flexibility* (`arXiv:2312.06061v1`):
- Equations `\eqref{eq:IPhflex1}`, `\eqref{eq:IPhflex-t1}`, `\eqref{eq:IPhflex2}`, and
  `\eqref{eq:IPhflex-t2}`.
- Repaired `Lemma~\ref{lem:equiv1}` (`ipHFlex1_iff_isRightSUF_and_lip` and
  `ipHFlex2_iff_isLeftSUF_and_rip`), together with compiling counterexamples on `LeftSUFLoop6` and
  `MulOpposite LeftSUFLoop6` to the left/right swap in `arXiv:2312.06061v1`.
- `Lemma~\ref{lem:sufip-alt}` (`suf_ip_isAlternative`): every SUF IP loop is alternative.
- Equations `\eqref{eq:IPuflex}`, `\eqref{eq:IPuflex-t}`, `\eqref{eq:IPuflex2}`, and
  `\eqref{eq:IPuflex-t2}`, and `Lemma~\ref{lem:equiv2}` (`ipUFlex_iff_isUniversallyFlexible_and_ip`
  and `ipUFlex2_iff_isUniversallyFlexible_and_ip`).
- `Theorem~\ref{thm:main1}` (`universallyFlexible_ip_isMoufang`): every universally flexible, IP
  loop is Moufang.

## Main declarations

- `Papers.arxiv_2312_06061.HasIPHFlex1`, `Papers.arxiv_2312_06061.HasIPHFlex2`,
  `Papers.arxiv_2312_06061.ipHFlex1_iff_isRightSUF_and_lip`,
  `Papers.arxiv_2312_06061.ipHFlex2_iff_isLeftSUF_and_rip`: inverse-property semi-universal
  flexibility equations and repaired `Lemma~\ref{lem:equiv1}`.
- `Papers.arxiv_2312_06061.leftSUFLoop6_counterexample_lem_equiv1_part1`,
  `Papers.arxiv_2312_06061.leftSUFLoop6_op_counterexample_lem_equiv1_part2`: compiling
  counterexamples to the swapped left/right wording in `Lemma~\ref{lem:equiv1}` of
  `arXiv:2312.06061v1`.
- `Papers.arxiv_2312_06061.suf_ip_isAlternative`: `Lemma~\ref{lem:sufip-alt}`.
- `Papers.arxiv_2312_06061.HasIPUFlex`, `Papers.arxiv_2312_06061.HasIPUFlex2`,
  `Papers.arxiv_2312_06061.ipUFlex_iff_isUniversallyFlexible_and_ip`,
  `Papers.arxiv_2312_06061.ipUFlex2_iff_isUniversallyFlexible_and_ip`: `Lemma~\ref{lem:equiv2}`.
- `Papers.arxiv_2312_06061.universallyFlexible_ip_isMoufang`: `Theorem~\ref{thm:main1}`.

## Source correspondence

- `main.tex`.

## Formalization Notes

- `Lemma~\ref{lem:equiv1}` (`main.tex`, `arXiv:2312.06061v1`,
  lines 406--412) swaps "left SUF LIP" and "right SUF RIP" between parts (1) and (2): equation
  `\eqref{eq:IPhflex1}` characterizes right SUF LIP loops, while `\eqref{eq:IPhflex2}`
  characterizes left SUF RIP loops (matching the prose immediately preceding the lemma). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06061

open Loop

section IPHFlex

/-- Equation `\eqref{eq:IPhflex1}`: `x * (v * (y * (v * x))) = (x * (v * y)) * (v * x)` for all
`v, x, y : L`. -/
def HasIPHFlex1 (L : Type*) [Loop L] : Prop :=
  ∀ v x y : L, x * (v * (y * (v * x))) = (x * (v * y)) * (v * x)

/-- Equation `\eqref{eq:IPhflex2}`: `(x * u) * ((y * u) * x) = (((x * u) * y) * u) * x` for all
`u, x, y : L`. -/
def HasIPHFlex2 (L : Type*) [Loop L] : Prop :=
  ∀ u x y : L, (x * u) * ((y * u) * x) = (((x * u) * y) * u) * x

variable {L : Type*} [Loop L]

private theorem ldiv_eq_leftInv_mul (hlip : HasLeftInverseProperty L) (a b : L) :
    Quasigroup.ldiv a b = leftInv a * b :=
  Quasigroup.ldiv_eq_iff.mpr <| by
    have h2 := hlip.hasTwoSidedInverses
    have h1 := hlip (leftInv a) b
    rwa [h2.leftInv_leftInv] at h1

private theorem rdiv_eq_mul_rightInv (hrip : HasRightInverseProperty L) (a b : L) :
    Quasigroup.rdiv a b = a * rightInv b :=
  Quasigroup.rdiv_eq_iff.mpr <| by
    have h2 := hrip.hasTwoSidedInverses
    have h1 := hrip (rightInv b) a
    rwa [← h2 (rightInv b), leftInv_rightInv] at h1

@[simp, grind =] theorem hasIPHFlex1_iff :
    HasIPHFlex1 L ↔ ∀ v x y : L, x * (v * (y * (v * x))) = (x * (v * y)) * (v * x) := Iff.rfl

@[simp, grind =] theorem hasIPHFlex2_iff :
    HasIPHFlex2 L ↔ ∀ u x y : L, (x * u) * ((y * u) * x) = (((x * u) * y) * u) * x := Iff.rfl

/-- Permutation commutator form `\eqref{eq:IPhflex-t1}` of `\eqref{eq:IPhflex1}`:
`R(vx)` commutes with `L(x) * L(v)`. -/
theorem hasIPHFlex1_iff_commute :
    HasIPHFlex1 L ↔ ∀ v x : L,
      Commute (Quasigroup.rightMulPerm (v * x))
        (Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm v) := by
  refine ⟨fun h v x ↦ Equiv.ext fun y ↦ (h v x y).symm, fun h v x y ↦ ?_⟩
  exact (Equiv.congr_fun (h v x) y).symm

/-- Permutation commutator form `\eqref{eq:IPhflex-t2}` of `\eqref{eq:IPhflex2}`:
`R(x) * R(u)` commutes with `L(xu)`. -/
theorem hasIPHFlex2_iff_commute :
    HasIPHFlex2 L ↔ ∀ u x : L,
      Commute (Quasigroup.rightMulPerm x * Quasigroup.rightMulPerm u)
        (Quasigroup.leftMulPerm (x * u)) := by
  refine ⟨fun h u x ↦ Equiv.ext fun y ↦ (h u x y).symm, fun h u x y ↦ ?_⟩
  exact (Equiv.congr_fun (h u x) y).symm

/-- Repaired `Lemma~\ref{lem:equiv1}(1)`: a loop satisfies `\eqref{eq:IPhflex1}` if and only if
it is a right SUF LIP loop. -/
theorem ipHFlex1_iff_isRightSUF_and_lip :
    HasIPHFlex1 L ↔ IsRightSUF L ∧ HasLeftInverseProperty L := by
  constructor
  · intro h
    have hflex : IsFlexible L := fun x y ↦ by
      have h1 := h 1 x y
      simpa only [one_mul] using h1.symm
    have h2 : HasTwoSidedInverses L := hflex.hasTwoSidedInverses
    have hlip : HasLeftInverseProperty L := fun v x ↦ by
      have h1 := h v x (leftInv v)
      rw [h2.mul_leftInv, mul_one] at h1
      exact Quasigroup.mul_left_cancel (x := v) (Quasigroup.mul_left_cancel (x := x) h1)
    have hldiv : ∀ v z : L, Quasigroup.ldiv v z = leftInv v * z := ldiv_eq_leftInv_mul hlip
    refine ⟨isRightSUF_iff_eq.mpr fun v x y ↦ ?_, hlip⟩
    have h1 := h (leftInv v) x y
    rwa [hldiv, hldiv, hldiv]
  · rintro ⟨hrsuf, hlip⟩ v x y
    have h2 : HasTwoSidedInverses L := hlip.hasTwoSidedInverses
    have hldiv : ∀ w z : L, Quasigroup.ldiv (leftInv w) z = w * z := fun w z ↦ by
      rw [ldiv_eq_leftInv_mul hlip, h2.leftInv_leftInv]
    have h1 := isRightSUF_iff_eq.mp hrsuf (leftInv v) x y
    rwa [hldiv, hldiv, hldiv] at h1

/-- Repaired `Lemma~\ref{lem:equiv1}(2)`: a loop satisfies `\eqref{eq:IPhflex2}` if and only if
it is a left SUF RIP loop. -/
theorem ipHFlex2_iff_isLeftSUF_and_rip :
    HasIPHFlex2 L ↔ IsLeftSUF L ∧ HasRightInverseProperty L := by
  have hop : HasIPHFlex1 (MulOpposite L) ↔ HasIPHFlex2 L := by
    refine ⟨fun h u x y ↦ ?_, fun h v x y ↦ ?_⟩
    · have hx := congrArg MulOpposite.unop
        (h (MulOpposite.op u) (MulOpposite.op x) (MulOpposite.op y))
      simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
      exact hx.symm
    · obtain ⟨v', rfl⟩ := MulOpposite.op_surjective v
      obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
      obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (h v' x' y').symm
  rw [← hop, ipHFlex1_iff_isRightSUF_and_lip, isRightSUF_mulOpposite_iff,
    hasLeftInverseProperty_mulOpposite_iff]

/-- Counterexample to the literal left/right swap in `Lemma~\ref{lem:equiv1}(1)` of
`arXiv:2312.06061v1`: `LeftSUFLoop6` is a left SUF LIP loop, yet does not satisfy
`\eqref{eq:IPhflex1}`. -/
theorem leftSUFLoop6_counterexample_lem_equiv1_part1 :
    IsLeftSUF LeftSUFLoop6 ∧ HasLeftInverseProperty LeftSUFLoop6 ∧ ¬ HasIPHFlex1 LeftSUFLoop6 := by
  refine ⟨LeftSUFLoop6.isLeftSUF, LeftSUFLoop6.hasLeftInverseProperty, fun h ↦ ?_⟩
  exact LeftSUFLoop6.not_isRightSUF (ipHFlex1_iff_isRightSUF_and_lip.mp h).1

/-- Counterexample to the literal left/right swap in `Lemma~\ref{lem:equiv1}(2)` of
`arXiv:2312.06061v1`: `MulOpposite LeftSUFLoop6` is a right SUF RIP loop, yet does not satisfy
`\eqref{eq:IPhflex2}`. -/
theorem leftSUFLoop6_op_counterexample_lem_equiv1_part2 :
    IsRightSUF (MulOpposite LeftSUFLoop6) ∧
      HasRightInverseProperty (MulOpposite LeftSUFLoop6) ∧
      ¬ HasIPHFlex2 (MulOpposite LeftSUFLoop6) := by
  refine ⟨isRightSUF_mulOpposite_iff.mpr LeftSUFLoop6.isLeftSUF,
    hasRightInverseProperty_mulOpposite_iff.mpr LeftSUFLoop6.hasLeftInverseProperty, fun h ↦ ?_⟩
  have h1 := (ipHFlex2_iff_isLeftSUF_and_rip.mp h).1
  exact LeftSUFLoop6.not_isRightSUF (isLeftSUF_mulOpposite_iff.mp h1)

end IPHFlex

/-! ### `Lemma~\ref{lem:sufip-alt}`: SUF IP Loops Are Alternative -/

section SUFIPAlternative
variable {L : Type*} [Loop L]

/-- `Lemma~\ref{lem:sufip-alt}`: every SUF IP loop is alternative. -/
theorem suf_ip_isAlternative (hsuf : IsSUF L) (hip : HasInverseProperty L) : IsAlternative L := by
  have hflex1 : HasIPHFlex1 L := ipHFlex1_iff_isRightSUF_and_lip.mpr ⟨hsuf.2, hip.1⟩
  have h2 : HasTwoSidedInverses L := hip.hasTwoSidedInverses
  have hyx_cancel : ∀ x y : L, (y * leftInv x) * x = y := fun x y ↦ by
    simpa only [rightInv_leftInv] using hip.2 (leftInv x) y
  have htmp1 : ∀ x y z : L,
      x * ((y * leftInv x) * (z * y)) = (x * ((y * leftInv x) * z)) * y := by
    intro x y z
    have h1 := hflex1 (y * leftInv x) x z
    rwa [hyx_cancel x y] at h1
  have htmp2 : ∀ x y z : L,
      (x * y) * (leftInv x * (z * y)) = ((x * y) * (leftInv x * z)) * y := by
    intro x y z
    have h1 := htmp1 (x * y) y z
    have hyxy : y * leftInv (x * y) = leftInv x := by
      rw [hip.leftInv_mul_rev]
      have h2' := hip.1 (leftInv y) (leftInv x)
      rwa [h2.leftInv_leftInv] at h2'
    rwa [hyxy] at h1
  have hralt : IsRightAlternative L := by
    intro x y
    have heq1 := htmp1 x y 1
    have heq2 := htmp2 x y 1
    simp only [mul_one, one_mul] at heq1 heq2
    have hmid : x * (y * leftInv x) = (x * y) * leftInv x := by
      apply Quasigroup.mul_right_cancel (x := x)
      rw [hsuf.isFlexible x (y * leftInv x), hyx_cancel x y, hyx_cancel x (x * y)]
    have h3 : x * ((y * leftInv x) * y) = (x * y) * (leftInv x * y) := by
      rw [heq1, hmid, ← heq2]
    rw [hsuf.isFlexible y (leftInv x)] at h3
    have h4 : x * (y * Quasigroup.ldiv x y) = (x * y) * Quasigroup.ldiv x y := by
      rwa [ldiv_eq_leftInv_mul hip.1]
    exact ((leftSUF_assoc_iff_assoc_ldiv_right hsuf.1 x y y).mpr h4.symm).symm
  refine ⟨?_, hralt⟩
  intro x y
  have h1 := congrArg leftInv (hralt (leftInv y) (leftInv x))
  simp only [hip.leftInv_mul_rev, h2.leftInv_leftInv] at h1
  exact h1

end SUFIPAlternative

/-! ### `Lemma~\ref{lem:equiv2}` and `Theorem~\ref{thm:main1}`: UF IP Loops Are Moufang -/

section UFIPMoufang

/-- Equation `\eqref{eq:IPuflex}`:
`(x * u) * (v * ((y * u) * (v * x))) = (((x * u) * (v * y)) * u) * (v * x)` for all `u, v, x, y`. -/
def HasIPUFlex (L : Type*) [Loop L] : Prop :=
  ∀ u v x y : L, (x * u) * (v * ((y * u) * (v * x))) = (((x * u) * (v * y)) * u) * (v * x)

/-- Equation `\eqref{eq:IPuflex2}`:
`u * ((v * x) * ((y * (x * u)) * v)) = ((u * ((v * x) * y)) * (x * u)) * v` for all `u, v, x, y`. -/
def HasIPUFlex2 (L : Type*) [Loop L] : Prop :=
  ∀ u v x y : L, u * ((v * x) * ((y * (x * u)) * v)) = ((u * ((v * x) * y)) * (x * u)) * v

variable {L : Type*} [Loop L]

@[simp, grind =] theorem hasIPUFlex_iff :
    HasIPUFlex L ↔ ∀ u v x y : L,
      (x * u) * (v * ((y * u) * (v * x))) = (((x * u) * (v * y)) * u) * (v * x) := Iff.rfl

@[simp, grind =] theorem hasIPUFlex2_iff :
    HasIPUFlex2 L ↔ ∀ u v x y : L,
      u * ((v * x) * ((y * (x * u)) * v)) = ((u * ((v * x) * y)) * (x * u)) * v := Iff.rfl

/-- Permutation commutator form `\eqref{eq:IPuflex-t}` of `\eqref{eq:IPuflex}`. -/
theorem hasIPUFlex_iff_commute :
    HasIPUFlex L ↔ ∀ u v x : L,
      Commute (Quasigroup.rightMulPerm (v * x) * Quasigroup.rightMulPerm u)
        (Quasigroup.leftMulPerm (x * u) * Quasigroup.leftMulPerm v) := by
  refine ⟨fun h u v x ↦ Equiv.ext fun y ↦ (h u v x y).symm, fun h u v x y ↦ ?_⟩
  exact (Equiv.congr_fun (h u v x) y).symm

/-- Permutation commutator form `\eqref{eq:IPuflex-t2}` of `\eqref{eq:IPuflex2}`. -/
theorem hasIPUFlex2_iff_commute :
    HasIPUFlex2 L ↔ ∀ u v x : L,
      Commute (Quasigroup.rightMulPerm v * Quasigroup.rightMulPerm (x * u))
        (Quasigroup.leftMulPerm u * Quasigroup.leftMulPerm (v * x)) := by
  refine ⟨fun h u v x ↦ Equiv.ext fun y ↦ (h u v x y).symm, fun h u v x y ↦ ?_⟩
  exact (Equiv.congr_fun (h u v x) y).symm

/-- Equivalence between `\eqref{eq:IPuflex}` and `\eqref{eq:IPuflex2}` in an IP loop. -/
private theorem hasIPUFlex_iff_hasIPUFlex2_of_ip (hip : HasInverseProperty L) :
    HasIPUFlex L ↔ HasIPUFlex2 L := by
  have h2 := hip.hasTwoSidedInverses
  constructor
  · intro h u v x y
    have h1 := h (x * u) (v * x) (leftInv x) y
    have hxu : leftInv x * (x * u) = u := hip.1 x u
    have hvx : (v * x) * leftInv x = v := by
      rw [h2 x]; exact hip.2 x v
    simp only [hxu, hvx] at h1
    exact h1
  · intro h u v x y
    have h1 := h (leftInv (leftInv x) * u) (v * leftInv (leftInv x)) (leftInv x) y
    rw [h2.leftInv_leftInv] at h1
    have hvx : (v * x) * leftInv x = v := by rw [h2 x]; exact hip.2 x v
    simp only [hip.1 x u, hvx] at h1
    exact h1

/-- `Lemma~\ref{lem:equiv2}`: a loop satisfies `\eqref{eq:IPuflex}` if and only if it is
universally flexible and has the inverse property. -/
theorem ipUFlex_iff_isUniversallyFlexible_and_ip :
    HasIPUFlex L ↔ IsUniversallyFlexible L ∧ HasInverseProperty L := by
  constructor
  · intro h
    have hip1 : HasIPHFlex1 L := fun v x y ↦ by
      have h1 := h 1 v x y
      simpa only [mul_one] using h1
    have hip2 : HasIPHFlex2 L := fun u x y ↦ by
      have h1 := h u 1 x y
      simpa only [one_mul] using h1
    obtain ⟨hrsuf, hlip⟩ := ipHFlex1_iff_isRightSUF_and_lip.mp hip1
    obtain ⟨hlsuf, hrip⟩ := ipHFlex2_iff_isLeftSUF_and_rip.mp hip2
    have hip : HasInverseProperty L := ⟨hlip, hrip⟩
    have h2 := hip.hasTwoSidedInverses
    refine ⟨isUniversallyFlexible_iff_eq.mpr fun u v x y ↦ ?_, hip⟩
    have h1 := h (leftInv u) (leftInv v) x y
    have hr : ∀ w z : L, Quasigroup.rdiv w z = w * leftInv z := fun w z ↦ by
      rw [rdiv_eq_mul_rightInv hrip, h2 z]
    have hl : ∀ w z : L, Quasigroup.ldiv w z = leftInv w * z := ldiv_eq_leftInv_mul hlip
    rw [hr, hl, hr, hl, hr, hl]
    exact h1
  · rintro ⟨huf, hip⟩ u v x y
    have h2 := hip.hasTwoSidedInverses
    have h1 := isUniversallyFlexible_iff_eq.mp huf (leftInv u) (leftInv v) x y
    have hr : ∀ w z : L, Quasigroup.rdiv w (leftInv z) = w * z := fun w z ↦ by
      rw [rdiv_eq_mul_rightInv hip.2, rightInv_leftInv]
    have hl : ∀ w z : L, Quasigroup.ldiv (leftInv w) z = w * z := fun w z ↦ by
      rw [ldiv_eq_leftInv_mul hip.1, h2.leftInv_leftInv]
    rwa [hr, hl, hr, hl, hr, hl] at h1

/-- `Lemma~\ref{lem:equiv2}` (second equation): a loop satisfies `\eqref{eq:IPuflex2}` if and only
if it is universally flexible and has the inverse property. -/
theorem ipUFlex2_iff_isUniversallyFlexible_and_ip :
    HasIPUFlex2 L ↔ IsUniversallyFlexible L ∧ HasInverseProperty L := by
  constructor
  · intro h
    have hip2 : HasIPHFlex2 L := fun u x y ↦ by
      have h1 := h 1 x u y
      simpa only [one_mul, mul_one] using h1
    obtain ⟨hlsuf, hrip⟩ := ipHFlex2_iff_isLeftSUF_and_rip.mp hip2
    have h2 : HasTwoSidedInverses L := hrip.hasTwoSidedInverses
    have hlip : HasLeftInverseProperty L := fun x u ↦ by
      have h1 := h u 1 x (leftInv x)
      simp only [one_mul, mul_one, h2.mul_leftInv] at h1
      exact Quasigroup.mul_left_cancel (x := x) (Quasigroup.mul_left_cancel (x := u) h1)
    have hip : HasInverseProperty L := ⟨hlip, hrip⟩
    exact ipUFlex_iff_isUniversallyFlexible_and_ip.mp
      ((hasIPUFlex_iff_hasIPUFlex2_of_ip hip).mpr h)
  · rintro ⟨huf, hip⟩
    exact (hasIPUFlex_iff_hasIPUFlex2_of_ip hip).mp
      (ipUFlex_iff_isUniversallyFlexible_and_ip.mpr ⟨huf, hip⟩)

/-- `Theorem~\ref{thm:main1}`: every universally flexible, IP loop is Moufang. -/
theorem universallyFlexible_ip_isMoufang (huf : IsUniversallyFlexible L)
    (hip : HasInverseProperty L) : IsMoufang L := by
  have hipuf2 : HasIPUFlex2 L := ipUFlex2_iff_isUniversallyFlexible_and_ip.mpr ⟨huf, hip⟩
  have halt : IsAlternative L := suf_ip_isAlternative huf.isSUF hip
  have h2 : HasTwoSidedInverses L := hip.hasTwoSidedInverses
  have hrip_li : ∀ a b : L, (a * leftInv b) * b = a := fun a b ↦ by
    simpa only [rightInv_leftInv] using hip.2 (leftInv b) a
  have hlip_li : ∀ a b : L, a * (leftInv a * b) = b := fun a b ↦ by
    have h' := hip.1 (leftInv a) b
    rwa [h2.leftInv_leftInv] at h'
  have hstep1 : ∀ u x z : L,
      (u * (z * leftInv x)) * x = (u * (z * leftInv (x * u))) * (x * u) := by
    intro u x z
    have h1 := hipuf2 u (leftInv x) x (z * leftInv (x * u))
    have hxx : leftInv x * x = 1 := leftInv_mul x
    have hzxu : ((z * leftInv (x * u)) * (x * u)) * leftInv x = z * leftInv x := by
      rw [hrip_li z (x * u)]
    rw [hxx, one_mul, one_mul, hzxu] at h1
    have h2' := congrArg (· * x) h1
    rwa [hrip_li _ x] at h2'
  have hstep2 : ∀ u v x : L,
      ((u * ((leftInv x * leftInv v) * leftInv x)) * x) * v = u * leftInv x := by
    intro u v x
    let z := leftInv (v * x)
    let y := leftInv (v * x) * (z * leftInv (x * u))
    have hz_eq : leftInv x * leftInv v = z := (hip.leftInv_mul_rev v x).symm
    have h1 := congrArg (· * v) (hstep1 u x z)
    have h2' := hipuf2 u v x y
    have hvxy : (v * x) * y = z * leftInv (x * u) := hlip_li (v * x) (z * leftInv (x * u))
    rw [hvxy] at h2'
    rw [hz_eq, h1, ← h2']
    have hy_alt : y = (leftInv (v * x) * leftInv (v * x)) * leftInv (x * u) := by
      dsimp [y, z]
      exact halt.1 (leftInv (v * x)) (leftInv (x * u))
    have hyxu : y * (x * u) = leftInv (v * x) * leftInv (v * x) := by
      rw [hy_alt, hrip_li _ (x * u)]
    have hyxuv : (y * (x * u)) * v = leftInv (v * x) * leftInv x := by
      rw [hyxu]
      have hav : leftInv (v * x) * v = leftInv x := by
        rw [hip.leftInv_mul_rev, hrip_li (leftInv x) v]
      rw [← halt.1 (leftInv (v * x)) v, hav]
    rw [hyxuv, hlip_li (v * x) (leftInv x)]
  rw [isMoufang_iff_N1]
  intro u x v
  have hN1 := hstep2 u (leftInv v) (leftInv x)
  rw [h2.leftInv_leftInv, h2.leftInv_leftInv] at hN1
  have hN1' := congrArg (fun w ↦ (w * v) * x) hN1
  rw [hrip_li _ v, hrip_li _ x, huf.isFlexible x v] at hN1'
  exact hN1'.symm

end UFIPMoufang

end Papers.arxiv_2312_06061
