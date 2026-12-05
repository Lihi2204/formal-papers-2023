module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00881.ComplementedMonoid
public import Papers.arxiv_2311_00881.Defs

/-!
# Complemented Presentation and Dehornoy's Cube Condition for $SB_n^+$

This module equips the positive singular braid monoid $SB_n^+$ with its canonical homogeneous
complemented presentation `sbComplementPresentation n` on `Gen n` (Corran, 2000), establishes the
multiplicative isomorphism `sbComplementEquiv n`, and proves Dehornoy's cube condition
`sbComplementPresentation_cubeCondition` for every $n \in \mathbb{N}$ via right-reversing
confluence, distant-generator reduction, and finite $3$- and $4$-strand verification.

## Main declarations

- `Papers.arxiv_2311_00881.sbComp`, `Papers.arxiv_2311_00881.sbComplementPresentation`:
  canonical homogeneous complemented presentation of $SB_n^+$ for arbitrary $n \in \mathbb{N}$.
- `Papers.arxiv_2311_00881.sbComplementEquiv`,
  `Papers.arxiv_2311_00881.lengthCount_sbComplementPresentation`,
  `Papers.arxiv_2311_00881.growthSeries_sbComplementPresentation`: multiplicative isomorphism
  `(sbComplementPresentation n).Presented ≃* PositiveSingularBraidMonoid n` and length-count
  preservation.
- `Papers.arxiv_2311_00881.sbComplementPresentation_cubeCondition`: Dehornoy's cube condition for
  `sbComplementPresentation n` for all $n \in \mathbb{N}$.

## Source correspondence

Foundational complemented-presentation and cube-condition verification supporting Section 2 of
A. L. Anisimov, G. A. Kameneva, and V. V. Vershinin, *On the generating
function and growth of the positive singular braid monoid* (`arXiv:2311.00881`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881

/-! ### Canonical complemented presentation of $SB_n^+$ -/

section ComplementedPresentationSBn

/-- Complement word assignment for pairs of standard generators of $SB_n^+$:
- `sbComp n a a = some []`
- `sbComp n (.sigma i) (.sigma j)`: `some [.sigma j, .sigma i]` if `|i - j| = 1`, else
  `some [.sigma j]`
- `sbComp n (.sing i) (.sing j)`: `none` if `|i - j| = 1`, else `some [.sing j]`
- `sbComp n (.sigma i) (.sing j)`: `some [.sigma j, .sing i]` if `|i - j| = 1`, else
  `some [.sing j]`
- `sbComp n (.sing i) (.sigma j)`: `some [.sigma j, .sigma i]` if `|i - j| = 1`, else
  `some [.sigma j]` -/
def sbComp (n : ℕ) : Gen n → Gen n → Option (List (Gen n))
  | .sigma i, .sigma j =>
      if i = j then some []
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then some [.sigma j, .sigma i]
      else some [.sigma j]
  | .sing i, .sing j =>
      if i = j then some []
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then none
      else some [.sing j]
  | .sigma i, .sing j =>
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then some [.sigma j, .sing i]
      else some [.sing j]
  | .sing i, .sigma j =>
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then some [.sigma j, .sigma i]
      else some [.sigma j]

@[simp, grind =]
theorem sbComp_self {n : ℕ} (a : Gen n) : sbComp n a a = some [] := by
  cases a with
  | sigma i => simp [sbComp]
  | sing i => simp [sbComp]

@[simp]
theorem sbComp_sigma_sigma_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sbComp n (.sigma i) (.sigma j) = some [.sigma j, .sigma i] := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [sbComp, hij, h]

@[simp]
theorem sbComp_sigma_sigma_of_far {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sbComp n (.sigma i) (.sigma j) = some [.sigma j] := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [sbComp, hij, hadj]

@[simp]
theorem sbComp_sing_sing_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sbComp n (.sing i) (.sing j) = none := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [sbComp, hij, h]

@[simp]
theorem sbComp_sing_sing_of_far {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sbComp n (.sing i) (.sing j) = some [.sing j] := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [sbComp, hij, hadj]

@[simp]
theorem sbComp_sigma_sing_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sbComp n (.sigma i) (.sing j) = some [.sigma j, .sing i] := by
  simp [sbComp, h]

@[simp]
theorem sbComp_sigma_sing_of_not_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
    sbComp n (.sigma i) (.sing j) = some [.sing j] := by
  have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [sbComp, hadj]

@[simp]
theorem sbComp_sing_sigma_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sbComp n (.sing i) (.sigma j) = some [.sigma j, .sigma i] := by
  simp [sbComp, h]

@[simp]
theorem sbComp_sing_sigma_of_not_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
    sbComp n (.sing i) (.sigma j) = some [.sigma j] := by
  have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [sbComp, hadj]

/-- If `sbComp n a b = some [b']`, then `b' = b` and `sbComp n b a = some [a]`. -/
theorem sbComp_singleton_eq {n : ℕ} {a b b' : Gen n}
    (h : sbComp n a b = some [b']) : b' = b ∧ sbComp n b a = some [a] := by
  rcases a with i | i <;> rcases b with j | j <;> simp only [sbComp] at h ⊢ <;>
    split_ifs at h ⊢ <;> cases h <;> first | exact ⟨rfl, rfl⟩ | omega

/-- The canonical homogeneous complemented presentation of the positive singular braid monoid
$SB_n^+$ on `Gen n`. -/
def sbComplementPresentation (n : ℕ) : Complemented.ComplementPresentation (Gen n) where
  comp := sbComp n
  comp_self := sbComp_self
  isSome_comm a b := by
    rcases a with i | i <;> rcases b with j | j <;> simp only [sbComp] <;>
      split_ifs <;> simp_all [eq_comm, or_comm]
  length_comm {a b u v} hu hv := by
    rcases a with i | i <;> rcases b with j | j <;> simp only [sbComp] at hu hv <;>
      split_ifs at hu hv <;> cases hu <;> cases hv <;> first | rfl | omega
  ne_nil_of_ne {a b u} hne hu := by
    rcases a with i | i <;> rcases b with j | j <;> simp only [sbComp] at hu <;>
      split_ifs at hu <;> cases hu <;> first | exact (hne (by subst_vars; rfl)).elim | simp

/-- Definitional unfolding of `(sbComplementPresentation n).comp`. -/
@[simp, grind =]
theorem sbComplementPresentation_comp (n : ℕ) :
    (sbComplementPresentation n).comp = sbComp n := rfl

/-- Canonical homomorphism
`(sbComplementPresentation n).Presented →* PositiveSingularBraidMonoid n`. -/
def sbComplementToPos (n : ℕ) :
    (sbComplementPresentation n).Presented →* PositiveSingularBraidMonoid n :=
  (sbComplementPresentation n).lift (ofGen (n := n)) fun {a b u v} hu hv ↦ by
    rw [sbComplementPresentation_comp] at hu hv
    rcases a with i | i <;> rcases b with j | j
    · by_cases hij : i = j
      · subst hij; rw [sbComp_self] at hu hv; cases hu; cases hv; rfl
      · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
        · rw [sbComp_sigma_sigma_of_adj hadj] at hu
          rw [sbComp_sigma_sigma_of_adj hadj.symm] at hv
          cases hu; cases hv
          simpa [ofGen_sigma, mul_assoc] using sigma_braid hadj
        · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
          have hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
          rw [sbComp_sigma_sigma_of_far hfar] at hu
          rw [sbComp_sigma_sigma_of_far hfar.symm] at hv
          cases hu; cases hv
          simpa [ofGen_sigma] using sigma_mul_sigma_comm hfar
    · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · rw [sbComp_sigma_sing_of_adj hadj] at hu
        rw [sbComp_sing_sigma_of_adj hadj.symm] at hv
        cases hu; cases hv
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ofGen_sigma, ofGen_sing, ← mul_assoc]
        rcases hadj with h | h
        · exact sigma_sigma_sing h
        · exact sigma_succ_sigma_sing h
      · have hnot : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i := by omega
        rw [sbComp_sigma_sing_of_not_adj hnot] at hu
        rw [sbComp_sing_sigma_of_not_adj ⟨hnot.2, hnot.1⟩] at hv
        cases hu; cases hv
        simpa [ofGen_sigma, ofGen_sing] using (sing_mul_sigma_comm ⟨hnot.2, hnot.1⟩).symm
    · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · rw [sbComp_sing_sigma_of_adj hadj] at hu
        rw [sbComp_sigma_sing_of_adj hadj.symm] at hv
        cases hu; cases hv
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ofGen_sigma, ofGen_sing, ← mul_assoc]
        rcases hadj with h | h
        · exact (sigma_succ_sigma_sing h).symm
        · exact (sigma_sigma_sing h).symm
      · have hnot : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i := by omega
        rw [sbComp_sing_sigma_of_not_adj hnot] at hu
        rw [sbComp_sigma_sing_of_not_adj ⟨hnot.2, hnot.1⟩] at hv
        cases hu; cases hv
        simpa [ofGen_sigma, ofGen_sing] using sing_mul_sigma_comm hnot
    · by_cases hij : i = j
      · subst hij; rw [sbComp_self] at hu hv; cases hu; cases hv; rfl
      · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
        · rw [sbComp_sing_sing_of_adj hadj] at hu; cases hu
        · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
          have hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
          rw [sbComp_sing_sing_of_far hfar] at hu
          rw [sbComp_sing_sing_of_far hfar.symm] at hv
          cases hu; cases hv
          simpa [ofGen_sing] using sing_mul_sing_comm hfar

/-- Canonical inverse homomorphism
`PositiveSingularBraidMonoid n →* (sbComplementPresentation n).Presented`. -/
def posToSbComplement (n : ℕ) :
    PositiveSingularBraidMonoid n →* (sbComplementPresentation n).Presented :=
  lift
    (fun i ↦ (sbComplementPresentation n).gen (.sigma i))
    (fun i ↦ (sbComplementPresentation n).gen (.sing i))
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sigma i) (.sigma j) = some [.sigma j] :=
        sbComp_sigma_sigma_of_far h
      have h2 : (sbComplementPresentation n).comp (.sigma j) (.sigma i) = some [.sigma i] :=
        sbComp_sigma_sigma_of_far h.symm
      simpa using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sing i) (.sing j) = some [.sing j] :=
        sbComp_sing_sing_of_far h
      have h2 : (sbComplementPresentation n).comp (.sing j) (.sing i) = some [.sing i] :=
        sbComp_sing_sing_of_far h.symm
      simpa using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sing i) (.sigma j) = some [.sigma j] :=
        sbComp_sing_sigma_of_not_adj h
      have h2 : (sbComplementPresentation n).comp (.sigma j) (.sing i) = some [.sing i] :=
        sbComp_sigma_sing_of_not_adj ⟨h.2, h.1⟩
      simpa using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sigma i) (.sigma j) =
          some [.sigma j, .sigma i] := sbComp_sigma_sigma_of_adj (Or.inl h)
      have h2 : (sbComplementPresentation n).comp (.sigma j) (.sigma i) =
          some [.sigma i, .sigma j] := sbComp_sigma_sigma_of_adj (Or.inr h)
      simpa [mul_assoc] using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sigma i) (.sing j) =
          some [.sigma j, .sing i] := sbComp_sigma_sing_of_adj (Or.inl h)
      have h2 : (sbComplementPresentation n).comp (.sing j) (.sigma i) =
          some [.sigma i, .sigma j] := sbComp_sing_sigma_of_adj (Or.inr h)
      simpa [mul_assoc] using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)
    (fun {i j} h ↦ by
      have h1 : (sbComplementPresentation n).comp (.sigma j) (.sing i) =
          some [.sigma i, .sing j] := sbComp_sigma_sing_of_adj (Or.inr h)
      have h2 : (sbComplementPresentation n).comp (.sing i) (.sigma j) =
          some [.sigma j, .sigma i] := sbComp_sing_sigma_of_adj (Or.inl h)
      simpa [mul_assoc] using (sbComplementPresentation n).gen_mul_ofWord_comp h1 h2)

/-- Multiplicative isomorphism identifying `(sbComplementPresentation n).Presented` with
`PositiveSingularBraidMonoid n` for every $n \in \mathbb{N}$. -/
def sbComplementEquiv (n : ℕ) :
    (sbComplementPresentation n).Presented ≃* PositiveSingularBraidMonoid n where
  toFun := sbComplementToPos n
  invFun := posToSbComplement n
  left_inv x := DFunLike.congr_fun
    ((sbComplementPresentation n).hom_ext (φ := (posToSbComplement n).comp (sbComplementToPos n))
      (ψ := MonoidHom.id _) fun s ↦ by cases s <;> rfl) x
  right_inv x := DFunLike.congr_fun
    (hom_ext (φ := (sbComplementToPos n).comp (posToSbComplement n)) (ψ := MonoidHom.id _)
      (fun _ ↦ rfl) (fun _ ↦ rfl)) x
  map_mul' := (sbComplementToPos n).map_mul

@[simp, grind =]
theorem sbComplementEquiv_gen (n : ℕ) (g : Gen n) :
    sbComplementEquiv n ((sbComplementPresentation n).gen g) = ofGen g := rfl

@[simp, grind =]
theorem sbComplementEquiv_symm_ofGen (n : ℕ) (g : Gen n) :
    (sbComplementEquiv n).symm (ofGen g) = (sbComplementPresentation n).gen g := by
  apply (sbComplementEquiv n).injective
  simp

@[simp, grind =]
theorem sbComplementEquiv_ofWord (n : ℕ) (w : List (Gen n)) :
    sbComplementEquiv n ((sbComplementPresentation n).ofWord w) = ofWord w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [Complemented.ComplementPresentation.ofWord_cons, map_mul, sbComplementEquiv_gen, ih,
      ofWord_cons]

@[simp, grind =]
theorem sbComplementEquiv_symm_ofWord (n : ℕ) (w : List (Gen n)) :
    (sbComplementEquiv n).symm (ofWord w) = (sbComplementPresentation n).ofWord w := by
  apply (sbComplementEquiv n).injective
  simp

@[simp, grind =]
theorem wordLen_sbComplementEquiv (n : ℕ) (x : (sbComplementPresentation n).Presented) :
    wordLen (sbComplementEquiv n x) = (sbComplementPresentation n).wordLen x := by
  rcases (sbComplementPresentation n).ofWord_surjective x with ⟨w, rfl⟩
  rw [sbComplementEquiv_ofWord, wordLen_ofWord,
    Complemented.ComplementPresentation.wordLen_ofWord]

/-- The spherical growth counts of `sbComplementPresentation n` equal `sbCount n k`. -/
theorem lengthCount_sbComplementPresentation (n k : ℕ) :
    (sbComplementPresentation n).lengthCount k = sbCount n k := by
  classical
  rw [Complemented.ComplementPresentation.lengthCount_def]
  symm
  refine sbCount_eq_of_mulEquiv (sbComplementEquiv n).symm
    ((sbComplementPresentation n).lengthSlice k) fun y ↦ ?_
  rw [(sbComplementPresentation n).mem_lengthSlice_iff, MulEquiv.symm_symm,
    ← wordLen_sbComplementEquiv n y]

/-- The spherical growth series of `sbComplementPresentation n` equals `sbGeneratingSeries n`. -/
theorem growthSeries_sbComplementPresentation (n : ℕ) :
    (sbComplementPresentation n).growthSeries = sbGeneratingSeries n := by
  ext k
  rw [(sbComplementPresentation n).coeff_growthSeries, coeff_sbGeneratingSeries,
    lengthCount_sbComplementPresentation]

end ComplementedPresentationSBn

/-! ### Right-reversing confluence, dead peaks, and Dehornoy's cube condition -/

section CubeConditionAllN

open Complemented

private def HasDeadPeak {S : Type*} (P : ComplementPresentation S)
    (w : List (Bool × S)) : Prop :=
  ∃ pre suf x y, w = pre ++ [(false, x), (true, y)] ++ suf ∧ P.comp x y = none

private lemma no_peak_terminal {S : Type*} (q₁ q₂ : List S)
    (pre suf : List (Bool × S)) (x y : S) :
    q₁.map (true, ·) ++ q₂.reverse.map (false, ·) ≠
      pre ++ [(false, x), (true, y)] ++ suf := by
  induction q₁ generalizing pre with
  | nil =>
    intro heq
    have hmem : (true, y) ∈ q₂.reverse.map (false, ·) := by
      rw [← List.nil_append (q₂.reverse.map _), ← List.map_nil, heq]
      simp
    rcases List.mem_map.mp hmem with ⟨_, _, hfalse⟩
    cases hfalse
  | cons a q₁ ih =>
    intro heq
    cases pre with
    | nil => simp at heq
    | cons hd pre' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      exact ih pre' heq.2

private lemma not_hasDeadPeak_terminal {S : Type*} (P : ComplementPresentation S)
    (q₁ q₂ : List S) :
    ¬ HasDeadPeak P (q₁.map (true, ·) ++ q₂.reverse.map (false, ·)) := by
  rintro ⟨pre, suf, x, y, heq, _⟩
  exact no_peak_terminal q₁ q₂ pre suf x y heq

private lemma not_revStep_terminal {S : Type*} (P : ComplementPresentation S)
    (q₁ q₂ : List S) (z : List (Bool × S)) :
    ¬ P.RevStep (q₁.map (true, ·) ++ q₂.reverse.map (false, ·)) z := by
  intro hs
  generalize hw_eq : q₁.map (true, ·) ++ q₂.reverse.map (false, ·) = w at hs
  cases hs with
  | mk pre suf x y _ _ _ _ => exact no_peak_terminal q₁ q₂ pre suf x y hw_eq

private lemma reflTransGen_revStep_terminal_eq {S : Type*} {P : ComplementPresentation S}
    {q₁ q₂ : List S} {z : List (Bool × S)}
    (hs : Relation.ReflTransGen P.RevStep (q₁.map (true, ·) ++ q₂.reverse.map (false, ·)) z) :
    z = q₁.map (true, ·) ++ q₂.reverse.map (false, ·) := by
  rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨y, hstep, _⟩
  · rfl
  · exact (not_revStep_terminal P q₁ q₂ y hstep).elim

private lemma revStep_append_left {S : Type*} {P : ComplementPresentation S}
    (pre : List (Bool × S)) {w₁ w₂ : List (Bool × S)} (hs : P.RevStep w₁ w₂) :
    P.RevStep (pre ++ w₁) (pre ++ w₂) := by
  cases hs with
  | mk p s a b u v hu hv =>
    simpa [List.append_assoc] using ComplementPresentation.RevStep.mk (pre ++ p) s a b u v hu hv

private lemma reflTransGen_revStep_append_left {S : Type*} {P : ComplementPresentation S}
    (pre : List (Bool × S)) {w₁ w₂ : List (Bool × S)}
    (hs : Relation.ReflTransGen P.RevStep w₁ w₂) :
    Relation.ReflTransGen P.RevStep (pre ++ w₁) (pre ++ w₂) := by
  induction hs with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (revStep_append_left pre hstep)

private lemma hasDeadPeak_of_revStep_aux {S : Type*} {P : ComplementPresentation S}
    {pre₁ suf₁ pre₂ suf₂ : List (Bool × S)} {a b x y : S} {u v : List S}
    (hw : pre₁ ++ [(false, a), (true, b)] ++ suf₁ = pre₂ ++ [(false, x), (true, y)] ++ suf₂)
    (hu : P.comp a b = some u) (hnone : P.comp x y = none) :
    HasDeadPeak P (pre₁ ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf₁) := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at hw
      rcases hw with ⟨rfl, rfl, _⟩
      rw [hu] at hnone; cases hnone
    | cons z₁ pre₂' =>
      cases pre₂' with
      | nil => simp at hw
      | cons z₂ pre₂'' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl, rfl⟩
        exact ⟨u.map (true, ·) ++ v.reverse.map (false, ·) ++ pre₂'', suf₂, x, y,
          by simp [List.append_assoc], hnone⟩
  | cons hd₁ pre₁' ih =>
    cases pre₂ with
    | nil =>
      cases pre₁' with
      | nil => simp at hw
      | cons hd₂ pre₁'' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl, rfl⟩
        exact ⟨[], pre₁'' ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf₁, x, y,
          by simp [List.append_assoc], hnone⟩
    | cons hd₂ pre₂' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw'⟩
      rcases ih hw' with ⟨p', s', x', y', heq', hn'⟩
      exact ⟨hd₁ :: p', s', x', y', congrArg (hd₁ :: ·) heq', hn'⟩

private lemma hasDeadPeak_of_revStep {S : Type*} {P : ComplementPresentation S}
    {w w' : List (Bool × S)} (hd : HasDeadPeak P w) (hs : P.RevStep w w') :
    HasDeadPeak P w' := by
  rcases hd with ⟨pre₂, suf₂, x, y, hw, hnone⟩
  cases hs with
  | mk pre₁ suf₁ a b u v hu _ => exact hasDeadPeak_of_revStep_aux hw hu hnone

private lemma hasDeadPeak_of_reflTransGen {S : Type*} {P : ComplementPresentation S}
    {w w' : List (Bool × S)} (hd : HasDeadPeak P w)
    (hs : Relation.ReflTransGen P.RevStep w w') : HasDeadPeak P w' := by
  induction hs with
  | refl => exact hd
  | tail _ hstep ih => exact hasDeadPeak_of_revStep ih hstep

private lemma revStep_diamond_aux {S : Type*} {P : ComplementPresentation S}
    {pre₁ suf₁ pre₂ suf₂ : List (Bool × S)} {a b c d : S} {u₁ v₁ u₂ v₂ : List S}
    (hw : pre₁ ++ [(false, a), (true, b)] ++ suf₁ = pre₂ ++ [(false, c), (true, d)] ++ suf₂)
    (hu₁ : P.comp a b = some u₁) (hv₁ : P.comp b a = some v₁)
    (hu₂ : P.comp c d = some u₂) (hv₂ : P.comp d c = some v₂) :
    pre₁ ++ u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ suf₁ =
        pre₂ ++ u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ suf₂ ∨
      ∃ w₃,
        P.RevStep (pre₁ ++ u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ suf₁) w₃ ∧
        P.RevStep (pre₂ ++ u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ suf₂) w₃ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at hw
      rcases hw with ⟨rfl, rfl, rfl⟩
      rw [hu₁] at hu₂; rw [hv₁] at hv₂; cases hu₂; cases hv₂
      exact Or.inl rfl
    | cons z₁ pre₂' =>
      cases pre₂' with
      | nil => simp at hw
      | cons z₂ pre₂'' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl, rfl⟩
        refine Or.inr ⟨u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ pre₂'' ++
          u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ suf₂, ?_, ?_⟩
        · simpa [List.append_assoc] using
            ComplementPresentation.RevStep.mk
              (u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ pre₂'')
              suf₂ c d u₂ v₂ hu₂ hv₂
        · simpa [List.append_assoc] using
            ComplementPresentation.RevStep.mk []
              (pre₂'' ++ u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ suf₂)
              a b u₁ v₁ hu₁ hv₁
  | cons hd₁ pre₁' ih =>
    cases pre₂ with
    | nil =>
      cases pre₁' with
      | nil => simp at hw
      | cons hd₂ pre₁'' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl, rfl⟩
        refine Or.inr ⟨u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ pre₁'' ++
          u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ suf₁, ?_, ?_⟩
        · simpa [List.append_assoc] using
            ComplementPresentation.RevStep.mk []
              (pre₁'' ++ u₁.map (true, ·) ++ v₁.reverse.map (false, ·) ++ suf₁)
              c d u₂ v₂ hu₂ hv₂
        · simpa [List.append_assoc] using
            ComplementPresentation.RevStep.mk
              (u₂.map (true, ·) ++ v₂.reverse.map (false, ·) ++ pre₁'')
              suf₁ a b u₁ v₁ hu₁ hv₁
    | cons hd₂ pre₂' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw'⟩
      rcases ih hw' with heq | ⟨w₃, hs₁, hs₂⟩
      · exact Or.inl (by simp only [List.cons_append]; rw [heq])
      · exact Or.inr ⟨hd₁ :: w₃,
          by simpa [List.append_assoc] using revStep_append_left [hd₁] hs₁,
          by simpa [List.append_assoc] using revStep_append_left [hd₁] hs₂⟩

private lemma revStep_diamond {S : Type*} {P : ComplementPresentation S}
    {w w₁ w₂ : List (Bool × S)} (h₁ : P.RevStep w w₁) (h₂ : P.RevStep w w₂) :
    w₁ = w₂ ∨ ∃ w₃, P.RevStep w₁ w₃ ∧ P.RevStep w₂ w₃ := by
  cases h₁ with
  | mk pre₁ suf₁ a b u₁ v₁ hu₁ hv₁ =>
    generalize hw_def : pre₁ ++ [(false, a), (true, b)] ++ suf₁ = w at h₂
    cases h₂ with
    | mk pre₂ suf₂ c d u₂ v₂ hu₂ hv₂ =>
      exact revStep_diamond_aux hw_def hu₁ hv₁ hu₂ hv₂

private lemma revStep_strip {S : Type*} {P : ComplementPresentation S}
    {w w₁ w₂ : List (Bool × S)} (h₁ : P.RevStep w w₁)
    (h₂ : Relation.ReflTransGen P.RevStep w w₂) :
    ∃ w₃, Relation.ReflTransGen P.RevStep w₁ w₃ ∧ Relation.ReflTransGen P.RevStep w₂ w₃ := by
  induction h₂ using Relation.ReflTransGen.head_induction_on generalizing w₁ with
  | refl => exact ⟨w₁, Relation.ReflTransGen.refl, Relation.ReflTransGen.single h₁⟩
  | @head w' u hstep hrest ih =>
    rcases revStep_diamond h₁ hstep with rfl | ⟨m, hm₁, hm₂⟩
    · exact ⟨w₂, hrest, Relation.ReflTransGen.refl⟩
    · rcases ih hm₂ with ⟨w₃, hw₁, hw₂⟩
      exact ⟨w₃, Relation.ReflTransGen.head hm₁ hw₁, hw₂⟩

private lemma revStep_confluent {S : Type*} {P : ComplementPresentation S}
    {w w₁ w₂ : List (Bool × S)}
    (h₁ : Relation.ReflTransGen P.RevStep w w₁)
    (h₂ : Relation.ReflTransGen P.RevStep w w₂) :
    ∃ w₃, Relation.ReflTransGen P.RevStep w₁ w₃ ∧ Relation.ReflTransGen P.RevStep w₂ w₃ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing w₂ with
  | refl => exact ⟨w₂, h₂, Relation.ReflTransGen.refl⟩
  | @head w' u hstep hrest ih =>
    rcases revStep_strip hstep h₂ with ⟨m, hm₁, hm₂⟩
    rcases ih hm₁ with ⟨w₃, hw₁, hw₂⟩
    exact ⟨w₃, hw₁, hm₂.trans hw₂⟩

private lemma not_reverses_of_deadPeak {S : Type*} {P : ComplementPresentation S}
    {x y q₁ q₂ : List S} {w : List (Bool × S)}
    (hreach : Relation.ReflTransGen P.RevStep (x.reverse.map (false, ·) ++ y.map (true, ·)) w)
    (hd : HasDeadPeak P w) : ¬ P.Reverses x y q₁ q₂ := by
  intro hrev
  rw [ComplementPresentation.reverses_def] at hrev
  rcases revStep_confluent hreach hrev with ⟨w₃, hw₃, hterm⟩
  rw [reflTransGen_revStep_terminal_eq hterm] at hw₃
  exact not_hasDeadPeak_terminal P q₁ q₂ (hasDeadPeak_of_reflTransGen hd hw₃)

private lemma map_true_append_map_false_inj_aux {S : Type*} {q₁ u₂ r₁ s₂ : List S}
    (h : q₁.map (true, ·) ++ u₂.map (false, ·) = r₁.map (true, ·) ++ s₂.map (false, ·)) :
    q₁ = r₁ ∧ u₂ = s₂ := by
  induction q₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil =>
      simp only [List.map_nil, List.nil_append] at h
      exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ h' ↦ by injection h') h⟩
    | cons _ _ => cases u₂ <;> simp at h
  | cons a q₁' ih =>
    cases r₁ with
    | nil => cases s₂ <;> simp at h
    | cons b r₁' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rcases ih h.2 with ⟨hq, hr⟩
      exact ⟨congrArg₂ List.cons h.1 hq, hr⟩

private lemma reverses_unique {S : Type*} {P : ComplementPresentation S}
    {x y r₁ r₂ q₁ q₂ : List S}
    (h₁ : P.Reverses x y r₁ r₂) (h₂ : P.Reverses x y q₁ q₂) :
    q₁ = r₁ ∧ q₂ = r₂ := by
  rw [ComplementPresentation.reverses_def] at h₁ h₂
  rcases revStep_confluent h₁ h₂ with ⟨w₃, hw₁, hw₂⟩
  have e₁ := reflTransGen_revStep_terminal_eq hw₁
  have e₂ := reflTransGen_revStep_terminal_eq hw₂
  rcases map_true_append_map_false_inj_aux (e₂.symm.trans e₁) with ⟨hq₁, hq₂⟩
  exact ⟨hq₁, List.reverse_injective hq₂⟩

private def flipRevWord {S : Type*} (w : List (Bool × S)) : List (Bool × S) :=
  (w.map fun p ↦ (!p.1, p.2)).reverse

private lemma revStep_flipRevWord {S : Type*} {P : ComplementPresentation S}
    {w₁ w₂ : List (Bool × S)} (hs : P.RevStep w₁ w₂) :
    P.RevStep (flipRevWord w₁) (flipRevWord w₂) := by
  cases hs with
  | mk pre suf a b u v hu hv =>
    have h1 : flipRevWord (pre ++ [(false, a), (true, b)] ++ suf) =
        flipRevWord suf ++ [(false, b), (true, a)] ++ flipRevWord pre := by
      simp [flipRevWord, List.map_append, List.reverse_append, List.append_assoc]
    have h2 : flipRevWord (pre ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf) =
        flipRevWord suf ++ v.map (true, ·) ++ u.reverse.map (false, ·) ++ flipRevWord pre := by
      simp [flipRevWord, List.map_append, List.reverse_append, Function.comp_def, List.append_assoc]
    rw [h1, h2]
    exact ComplementPresentation.RevStep.mk (flipRevWord suf) (flipRevWord pre) b a v u hv hu

private lemma reflTransGen_revStep_flipRevWord {S : Type*} {P : ComplementPresentation S}
    {w₁ w₂ : List (Bool × S)} (h : Relation.ReflTransGen P.RevStep w₁ w₂) :
    Relation.ReflTransGen P.RevStep (flipRevWord w₁) (flipRevWord w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (revStep_flipRevWord hstep)

private lemma reverses_symm {S : Type*} {P : ComplementPresentation S}
    {x y q₁ q₂ : List S} (h : P.Reverses x y q₁ q₂) : P.Reverses y x q₂ q₁ := by
  rw [ComplementPresentation.reverses_def] at h ⊢
  have hflip := reflTransGen_revStep_flipRevWord h
  have hstart : flipRevWord (x.reverse.map (false, ·) ++ y.map (true, ·)) =
      y.reverse.map (false, ·) ++ x.map (true, ·) := by
    simp [flipRevWord, List.map_append, List.reverse_append, Function.comp_def]
  have hend : flipRevWord (q₁.map (true, ·) ++ q₂.reverse.map (false, ·)) =
      q₂.map (true, ·) ++ q₁.reverse.map (false, ·) := by
    simp [flipRevWord, List.map_append, List.reverse_append, Function.comp_def]
  rwa [hstart, hend] at hflip

private lemma reverses_comm_word {S : Type*} {P : ComplementPresentation S}
    {a : S} {ys : List S}
    (hcomm : ∀ y ∈ ys, P.comp a y = some [y] ∧ P.comp y a = some [a]) :
    P.Reverses [a] ys ys [a] := by
  rw [ComplementPresentation.reverses_def]
  induction ys with
  | nil => exact Relation.ReflTransGen.refl
  | cons y ys ih =>
    rcases hcomm y List.mem_cons_self with ⟨hay, hya⟩
    have h1 : P.RevStep
        ([a].reverse.map (false, ·) ++ (y :: ys).map (true, ·))
        ([(true, y)] ++ ([a].reverse.map (false, ·) ++ ys.map (true, ·))) := by
      simpa using ComplementPresentation.RevStep.mk [] (ys.map (true, ·)) a y [y] [a] hay hya
    have h2 := reflTransGen_revStep_append_left [(true, y)]
      (ih fun z hz ↦ hcomm z (List.mem_cons_of_mem y hz))
    exact Relation.ReflTransGen.head h1 (by simpa [List.append_assoc] using h2)

/-! ### Distant-generator reduction for `sbComplementPresentation n` -/

private def genIdx {n : ℕ} : Gen n → ℕ
  | .sigma i => i.val
  | .sing i => i.val

private lemma genIdx_lt {n : ℕ} (g : Gen n) : genIdx g < n - 1 := by
  cases g with
  | sigma i => exact i.isLt
  | sing i => exact i.isLt

private lemma genIdx_mem_sbComp {n : ℕ} {x y g : Gen n} {u : List (Gen n)}
    (hu : sbComp n x y = some u) (hg : g ∈ u) :
    genIdx g = genIdx x ∨ genIdx g = genIdx y := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [sbComp] at hu <;>
    split_ifs at hu <;> cases hu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl <;> simp [genIdx]

private lemma sbComp_comm_of_far {n : ℕ} (x y : Gen n)
    (h : genIdx x + 2 ≤ genIdx y ∨ genIdx y + 2 ≤ genIdx x) :
    sbComp n x y = some [y] ∧ sbComp n y x = some [x] := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [genIdx] at h
  · exact ⟨sbComp_sigma_sigma_of_far h, sbComp_sigma_sigma_of_far h.symm⟩
  · exact ⟨sbComp_sigma_sing_of_not_adj ⟨by omega, by omega⟩,
      sbComp_sing_sigma_of_not_adj ⟨by omega, by omega⟩⟩
  · exact ⟨sbComp_sing_sigma_of_not_adj ⟨by omega, by omega⟩,
      sbComp_sigma_sing_of_not_adj ⟨by omega, by omega⟩⟩
  · exact ⟨sbComp_sing_sing_of_far h, sbComp_sing_sing_of_far h.symm⟩

private lemma sbComp_comm_mem_of_comm {n : ℕ} {k a b g : Gen n} {uab : List (Gen n)}
    (hka : sbComp n k a = some [a]) (hak : sbComp n a k = some [k])
    (hkb : sbComp n k b = some [b]) (hbk : sbComp n b k = some [k])
    (hab : sbComp n a b = some uab) (hg : g ∈ uab) :
    sbComp n k g = some [g] ∧ sbComp n g k = some [k] := by
  have hfar_or : ∀ x : Gen n, sbComp n k x = some [x] →
      genIdx x = genIdx k ∨ (genIdx k + 2 ≤ genIdx x ∨ genIdx x + 2 ≤ genIdx k) := by
    intro x hx
    rcases k with ik | ik <;> rcases x with ix | ix <;>
      simp only [sbComp] at hx <;> split_ifs at hx <;> cases hx <;>
      simp only [genIdx] <;> omega
  rcases hfar_or a hka with h_ak | h_ak_far
  · rcases hfar_or b hkb with h_bk | h_bk_far
    · exfalso
      have hk_ne_a : k ≠ a := by rintro rfl; rw [sbComp_self] at hka; cases hka
      have hk_ne_b : k ≠ b := by rintro rfl; rw [sbComp_self] at hkb; cases hkb
      have ha_eq_b : a = b := by
        rcases k with ik | ik <;> rcases a with ia | ia <;> rcases b with ib | ib <;>
          simp only [genIdx] at h_ak h_bk
        all_goals first
          | exact absurd (congrArg Gen.sigma (Fin.ext h_ak.symm)) hk_ne_a
          | exact absurd (congrArg Gen.sigma (Fin.ext h_bk.symm)) hk_ne_b
          | exact absurd (congrArg Gen.sing (Fin.ext h_ak.symm)) hk_ne_a
          | exact absurd (congrArg Gen.sing (Fin.ext h_bk.symm)) hk_ne_b
          | exact congrArg Gen.sigma (Fin.ext (h_ak.trans h_bk.symm))
          | exact congrArg Gen.sing (Fin.ext (h_ak.trans h_bk.symm))
      subst ha_eq_b
      rw [sbComp_self] at hab; cases hab; cases hg
    · have h_ab_far : genIdx a + 2 ≤ genIdx b ∨ genIdx b + 2 ≤ genIdx a := by omega
      rw [(sbComp_comm_of_far a b h_ab_far).1] at hab
      cases hab
      rcases List.mem_singleton.mp hg with rfl
      exact ⟨hkb, hbk⟩
  · rcases hfar_or b hkb with h_bk | h_bk_far
    · have h_ab_far : genIdx a + 2 ≤ genIdx b ∨ genIdx b + 2 ≤ genIdx a := by omega
      rw [(sbComp_comm_of_far a b h_ab_far).1] at hab
      cases hab
      rcases List.mem_singleton.mp hg with rfl
      exact ⟨hkb, hbk⟩
    · apply sbComp_comm_of_far
      rcases genIdx_mem_sbComp hab hg with h | h <;> rw [h]
      · exact h_ak_far
      · exact h_bk_far

private lemma gen_mul_ofWord_comm_of_all {S : Type*} {P : ComplementPresentation S}
    {k : S} {w : List S}
    (h : ∀ g ∈ w, P.comp k g = some [g] ∧ P.comp g k = some [k]) :
    P.gen k * P.ofWord w = P.ofWord w * P.gen k := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rcases h g List.mem_cons_self with ⟨hkg, hgk⟩
    have hg : P.gen k * P.gen g = P.gen g * P.gen k := by
      simpa using P.gen_mul_ofWord_comp hkg hgk
    rw [ComplementPresentation.ofWord_cons, ← mul_assoc, hg, mul_assoc,
      ih (fun z hz ↦ h z (List.mem_cons_of_mem g hz)), ← mul_assoc]

private lemma cube_of_comm_k {n : ℕ} {a k b : Gen n} {uak uka ukb ubk q₁ q₂ : List (Gen n)}
    (huak : sbComp n a k = some uak) (huka : sbComp n k a = some uka)
    (hukb : sbComp n k b = some ukb) (hubk : sbComp n b k = some ubk)
    (hka : sbComp n k a = some [a]) (hak : sbComp n a k = some [k])
    (hkb : sbComp n k b = some [b]) (hbk : sbComp n b k = some [k])
    (hrev : (sbComplementPresentation n).Reverses uka ukb q₁ q₂) :
    ∃ uab uba : List (Gen n), ∃ q₃ : (sbComplementPresentation n).Presented,
      sbComp n a b = some uab ∧ sbComp n b a = some uba ∧
      (sbComplementPresentation n).ofWord uak * (sbComplementPresentation n).ofWord q₁ =
        (sbComplementPresentation n).ofWord uab * q₃ ∧
      (sbComplementPresentation n).ofWord ubk * (sbComplementPresentation n).ofWord q₂ =
        (sbComplementPresentation n).ofWord uba * q₃ := by
  rw [huka] at hka; cases hka
  rw [huak] at hak; cases hak
  rw [hukb] at hkb; cases hkb
  rw [hubk] at hbk; cases hbk
  obtain hab_comp | ⟨uab, hab_comp⟩ := Option.eq_none_or_eq_some (sbComp n a b)
  · exact (not_reverses_of_deadPeak Relation.ReflTransGen.refl
      ⟨[], [], a, b, rfl, hab_comp⟩ hrev).elim
  · have hba_some : (sbComp n b a).isSome :=
      ((sbComplementPresentation n).isSome_comm a b).mp (by simp [hab_comp])
    rcases Option.isSome_iff_exists.mp hba_some with ⟨uba, hba_comp⟩
    have hrev1 : (sbComplementPresentation n).Reverses [a] [b] uab uba :=
      (sbComplementPresentation n).reverses_singleton hab_comp hba_comp
    rcases reverses_unique hrev1 hrev with ⟨rfl, rfl⟩
    refine ⟨q₁, q₂, (sbComplementPresentation n).gen k, hab_comp, hba_comp, ?_, ?_⟩
    · have hcomm : ∀ g ∈ q₁, sbComp n k g = some [g] ∧ sbComp n g k = some [k] :=
        fun g hg ↦ sbComp_comm_mem_of_comm huka huak hukb hubk hab_comp hg
      simpa using gen_mul_ofWord_comm_of_all hcomm
    · have hcomm : ∀ g ∈ q₂, sbComp n k g = some [g] ∧ sbComp n g k = some [k] :=
        fun g hg ↦ sbComp_comm_mem_of_comm hukb hubk huka huak hba_comp hg
      simpa using gen_mul_ofWord_comm_of_all hcomm

private lemma cube_of_far_a {n : ℕ} {a k b : Gen n} {uak uka ukb ubk q₁ q₂ : List (Gen n)}
    (huak : sbComp n a k = some uak) (huka : sbComp n k a = some uka)
    (hukb : sbComp n k b = some ukb) (hubk : sbComp n b k = some ubk)
    (ha_k : genIdx a + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx a)
    (ha_b : genIdx a + 2 ≤ genIdx b ∨ genIdx b + 2 ≤ genIdx a)
    (hrev : (sbComplementPresentation n).Reverses uka ukb q₁ q₂) :
    ∃ uab uba : List (Gen n), ∃ q₃ : (sbComplementPresentation n).Presented,
      sbComp n a b = some uab ∧ sbComp n b a = some uba ∧
      (sbComplementPresentation n).ofWord uak * (sbComplementPresentation n).ofWord q₁ =
        (sbComplementPresentation n).ofWord uab * q₃ ∧
      (sbComplementPresentation n).ofWord ubk * (sbComplementPresentation n).ofWord q₂ =
        (sbComplementPresentation n).ofWord uba * q₃ := by
  rcases sbComp_comm_of_far a k ha_k with ⟨hak, hka⟩
  rcases sbComp_comm_of_far a b ha_b with ⟨hab, hba⟩
  rw [huak] at hak; cases hak
  rw [huka] at hka; cases hka
  have hcomm_ukb : ∀ g ∈ ukb, sbComp n a g = some [g] ∧ sbComp n g a = some [a] := by
    intro g hg
    apply sbComp_comm_of_far
    rcases genIdx_mem_sbComp hukb hg with h | h <;> rw [h]
    · exact ha_k
    · exact ha_b
  rcases reverses_unique (reverses_comm_word hcomm_ukb) hrev with ⟨rfl, rfl⟩
  refine ⟨[b], [a], (sbComplementPresentation n).ofWord ubk, hab, hba, ?_, ?_⟩
  · simpa using (sbComplementPresentation n).gen_mul_ofWord_comp hukb hubk
  · have hcomm_ubk : ∀ g ∈ ubk, sbComp n a g = some [g] ∧ sbComp n g a = some [a] := by
      intro g hg
      apply sbComp_comm_of_far
      rcases genIdx_mem_sbComp hubk hg with h | h <;> rw [h]
      · exact ha_b
      · exact ha_k
    simpa using (gen_mul_ofWord_comm_of_all hcomm_ubk).symm

private lemma cube_of_far_b {n : ℕ} {a k b : Gen n} {uak uka ukb ubk q₁ q₂ : List (Gen n)}
    (huak : sbComp n a k = some uak) (huka : sbComp n k a = some uka)
    (hukb : sbComp n k b = some ukb) (hubk : sbComp n b k = some ubk)
    (hb_k : genIdx b + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx b)
    (hb_a : genIdx b + 2 ≤ genIdx a ∨ genIdx a + 2 ≤ genIdx b)
    (hrev : (sbComplementPresentation n).Reverses uka ukb q₁ q₂) :
    ∃ uab uba : List (Gen n), ∃ q₃ : (sbComplementPresentation n).Presented,
      sbComp n a b = some uab ∧ sbComp n b a = some uba ∧
      (sbComplementPresentation n).ofWord uak * (sbComplementPresentation n).ofWord q₁ =
        (sbComplementPresentation n).ofWord uab * q₃ ∧
      (sbComplementPresentation n).ofWord ubk * (sbComplementPresentation n).ofWord q₂ =
        (sbComplementPresentation n).ofWord uba * q₃ := by
  rcases cube_of_far_a hubk hukb huka huak hb_k hb_a (reverses_symm hrev) with
    ⟨uba, uab, q₃, huba, huab, h1, h2⟩
  exact ⟨uab, uba, q₃, huab, huba, h2, h1⟩

/-! ### Index-preserving embeddings and finite $3$- and $4$-strand verification -/

private def embedGen {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) : Gen m → Gen n
  | .sigma i => .sigma (f i)
  | .sing i => .sing (f i)

private lemma sbComp_embedGen {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j)
    (x y : Gen m) :
    sbComp n (embedGen f x) (embedGen f y) = (sbComp m x y).map (List.map (embedGen f)) := by
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [embedGen, sbComp, hf.eq_iff, hadj i j, hadj j i] <;>
    split_ifs <;> rfl

private def embedPresented {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j) :
    (sbComplementPresentation m).Presented →* (sbComplementPresentation n).Presented :=
  (sbComplementPresentation m).lift (fun g ↦ (sbComplementPresentation n).gen (embedGen f g))
    fun {a b u v} hu hv ↦ by
      rw [sbComplementPresentation_comp] at hu hv
      have hu' : sbComp n (embedGen f a) (embedGen f b) = some (u.map (embedGen f)) := by
        rw [sbComp_embedGen hf hadj, hu]; rfl
      have hv' : sbComp n (embedGen f b) (embedGen f a) = some (v.map (embedGen f)) := by
        rw [sbComp_embedGen hf hadj, hv]; rfl
      have hrel := (sbComplementPresentation n).gen_mul_ofWord_comp hu' hv'
      have hmap : ∀ l : List (Gen m),
          (l.map fun g ↦ (sbComplementPresentation n).gen (embedGen f g)).prod =
            (sbComplementPresentation n).ofWord (l.map (embedGen f)) := by
        intro l
        induction l with
        | nil => rfl
        | cons g l ih => simp [ih]
      simpa [hmap] using hrel

private lemma embedPresented_ofWord {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j)
    (w : List (Gen m)) :
    embedPresented hf hadj ((sbComplementPresentation m).ofWord w) =
      (sbComplementPresentation n).ofWord (w.map (embedGen f)) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [ComplementPresentation.ofWord_cons, map_mul, ih]
    rfl

private lemma eq_pos_append_inv_of_no_peak {S : Type*} (w : List (Bool × S))
    (h : ∀ pre suf a b, w ≠ pre ++ [(false, a), (true, b)] ++ suf) :
    ∃ v' u' : List S, w = v'.map (true, ·) ++ u'.reverse.map (false, ·) := by
  induction w with
  | nil => exact ⟨[], [], rfl⟩
  | cons hd tl ih =>
    have htl : ∀ pre suf a b, tl ≠ pre ++ [(false, a), (true, b)] ++ suf :=
      fun pre suf a b heq ↦ h (hd :: pre) suf a b (by simp [heq])
    rcases ih htl with ⟨v', u', rfl⟩
    rcases hd with ⟨sgn, s⟩
    cases sgn with
    | true => exact ⟨s :: v', u', rfl⟩
    | false =>
      cases v' with
      | nil => exact ⟨[], u' ++ [s], by simp⟩
      | cons b v'' =>
        exact (h [] (v''.map (true, ·) ++ u'.reverse.map (false, ·)) s b (by simp)).elim

private lemma revStep_of_embedGen {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j)
    {w : List (Bool × Gen m)} {z : List (Bool × Gen n)}
    (hs : (sbComplementPresentation n).RevStep (w.map (Prod.map id (embedGen f))) z) :
    ∃ w' : List (Bool × Gen m),
      (sbComplementPresentation m).RevStep w w' ∧ z = w'.map (Prod.map id (embedGen f)) := by
  generalize hw_eq : w.map (Prod.map id (embedGen f)) = wn at hs
  cases hs with
  | mk pre suf an bn un vn hun hvn =>
    rcases List.map_eq_append_iff.mp hw_eq with ⟨front_m, suf_m, hwm, hfront_eq, hsuf_eq⟩
    subst hwm
    rcases List.map_eq_append_iff.mp hfront_eq with ⟨pre_m, mid_m, hfront_m, hpre_eq, hmid_eq⟩
    subst hfront_m
    cases mid_m with
    | nil => simp at hmid_eq
    | cons p₁ mid_m' =>
      cases mid_m' with
      | nil => simp at hmid_eq
      | cons p₂ mid_m'' =>
        cases mid_m'' with
        | cons _ _ => simp at hmid_eq
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmid_eq
          rcases hmid_eq with ⟨hp₁, hp₂, _⟩
          rcases p₁ with ⟨s₁, g₁⟩
          rcases p₂ with ⟨s₂, g₂⟩
          simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hp₁ hp₂
          rcases hp₁ with ⟨rfl, rfl⟩
          rcases hp₂ with ⟨rfl, rfl⟩
          have hu_opt := sbComp_embedGen hf hadj g₁ g₂
          rw [sbComplementPresentation_comp] at hun hvn
          rw [hun] at hu_opt
          cases hu_m : sbComp m g₁ g₂ with
          | none => rw [hu_m] at hu_opt; cases hu_opt
          | some u_m =>
            rw [hu_m, Option.map_some] at hu_opt
            have hu_eq : u_m.map (embedGen f) = un := Option.some.inj hu_opt.symm
            have hv_opt := sbComp_embedGen hf hadj g₂ g₁
            rw [hvn] at hv_opt
            cases hv_m : sbComp m g₂ g₁ with
            | none => rw [hv_m] at hv_opt; cases hv_opt
            | some v_m =>
              rw [hv_m, Option.map_some] at hv_opt
              have hv_eq : v_m.map (embedGen f) = vn := Option.some.inj hv_opt.symm
              refine ⟨pre_m ++ u_m.map (true, ·) ++ v_m.reverse.map (false, ·) ++ suf_m,
                ComplementPresentation.RevStep.mk pre_m suf_m g₁ g₂ u_m v_m hu_m hv_m, ?_⟩
              simp [hpre_eq, hsuf_eq, ← hu_eq, ← hv_eq, List.map_append, List.map_reverse,
                Function.comp_def, List.append_assoc]

private lemma reverses_of_embedGen {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j)
    {uka ukb : List (Gen m)} {q₁ q₂ : List (Gen n)}
    (hrev : (sbComplementPresentation n).Reverses
      (uka.map (embedGen f)) (ukb.map (embedGen f)) q₁ q₂) :
    ∃ r₁ r₂ : List (Gen m),
      (sbComplementPresentation m).Reverses uka ukb r₁ r₂ ∧
      q₁ = r₁.map (embedGen f) ∧ q₂ = r₂.map (embedGen f) := by
  change Relation.ReflTransGen (sbComplementPresentation n).RevStep _ _ at hrev
  have hstart :
      (uka.map (embedGen f)).reverse.map (false, ·) ++ (ukb.map (embedGen f)).map (true, ·) =
      (uka.reverse.map (false, ·) ++ ukb.map (true, ·)).map (Prod.map id (embedGen f)) := by
    simp [List.map_append, List.map_reverse, Function.comp_def]
  rw [hstart] at hrev
  generalize hw₀ : uka.reverse.map (false, ·) ++ ukb.map (true, ·) = w₀ at hrev
  generalize hwn : q₁.map (true, ·) ++ q₂.reverse.map (false, ·) = wn at hrev
  have hlift : ∀ z : List (Bool × Gen n),
      Relation.ReflTransGen (sbComplementPresentation n).RevStep
        (w₀.map (Prod.map id (embedGen f))) z →
      ∃ w' : List (Bool × Gen m),
        Relation.ReflTransGen (sbComplementPresentation m).RevStep w₀ w' ∧
        z = w'.map (Prod.map id (embedGen f)) := by
    intro z hz
    induction hz with
    | refl => exact ⟨w₀, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w_mid, hsteps_m, rfl⟩
      rcases revStep_of_embedGen hf hadj hstep with ⟨w_next, hstep_m, rfl⟩
      exact ⟨w_next, hsteps_m.tail hstep_m, rfl⟩
  rcases hlift wn hrev with ⟨w_end, hsteps_m, heq_end⟩
  have hsplit : ∃ r₁ r₂ : List (Gen m),
      w_end = r₁.map (true, ·) ++ r₂.reverse.map (false, ·) := by
    apply eq_pos_append_inv_of_no_peak
    rintro pre suf x y rfl
    have hbad : q₁.map (true, ·) ++ q₂.reverse.map (false, ·) =
        pre.map (Prod.map id (embedGen f)) ++
          [(false, embedGen f x), (true, embedGen f y)] ++
          suf.map (Prod.map id (embedGen f)) := by
      rw [hwn, heq_end]
      simp [List.map_append, List.append_assoc]
    exact no_peak_terminal q₁ q₂ _ _ _ _ hbad
  rcases hsplit with ⟨r₁, r₂, rfl⟩
  have hmap_end :
      (r₁.map (embedGen f)).map (true, ·) ++ (r₂.map (embedGen f)).reverse.map (false, ·) =
      q₁.map (true, ·) ++ q₂.reverse.map (false, ·) := by
    rw [hwn, heq_end]
    simp [List.map_append, List.map_reverse, Function.comp_def]
  rcases map_true_append_map_false_inj_aux hmap_end with ⟨hq₁, hq₂⟩
  have hrev_m : (sbComplementPresentation m).Reverses uka ukb r₁ r₂ := by
    rw [ComplementPresentation.reverses_def, hw₀]
    exact hsteps_m
  exact ⟨r₁, r₂, hrev_m, hq₁.symm, (List.reverse_injective hq₂).symm⟩

private lemma cube_of_embedGen {m n : ℕ} {f : Fin (m - 1) → Fin (n - 1)}
    (hf : Function.Injective f)
    (hadj : ∀ i j : Fin (m - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j)
    (hCube : (sbComplementPresentation m).SatisfiesCubeCondition)
    {a₀ k₀ b₀ : Gen m} {uak uka ukb ubk q₁ q₂ : List (Gen n)}
    (hab : embedGen f a₀ ≠ embedGen f b₀)
    (hak : embedGen f a₀ ≠ embedGen f k₀)
    (hbk : embedGen f b₀ ≠ embedGen f k₀)
    (huak : sbComp n (embedGen f a₀) (embedGen f k₀) = some uak)
    (huka : sbComp n (embedGen f k₀) (embedGen f a₀) = some uka)
    (hukb : sbComp n (embedGen f k₀) (embedGen f b₀) = some ukb)
    (hubk : sbComp n (embedGen f b₀) (embedGen f k₀) = some ubk)
    (hrev : (sbComplementPresentation n).Reverses uka ukb q₁ q₂) :
    ∃ uab uba : List (Gen n), ∃ q₃ : (sbComplementPresentation n).Presented,
      sbComp n (embedGen f a₀) (embedGen f b₀) = some uab ∧
      sbComp n (embedGen f b₀) (embedGen f a₀) = some uba ∧
      (sbComplementPresentation n).ofWord uak * (sbComplementPresentation n).ofWord q₁ =
        (sbComplementPresentation n).ofWord uab * q₃ ∧
      (sbComplementPresentation n).ofWord ubk * (sbComplementPresentation n).ofWord q₂ =
        (sbComplementPresentation n).ofWord uba * q₃ := by
  have extract : ∀ {x y : Gen m} {u : List (Gen n)},
      sbComp n (embedGen f x) (embedGen f y) = some u →
      ∃ u₀ : List (Gen m), sbComp m x y = some u₀ ∧ u = u₀.map (embedGen f) := by
    intro x y u h
    rw [sbComp_embedGen hf hadj] at h
    cases hm : sbComp m x y with
    | none => rw [hm] at h; cases h
    | some u₀ =>
      rw [hm, Option.map_some] at h
      exact ⟨u₀, rfl, (Option.some.inj h).symm⟩
  rcases extract huak with ⟨uak₀, huak₀, rfl⟩
  rcases extract huka with ⟨uka₀, huka₀, rfl⟩
  rcases extract hukb with ⟨ukb₀, hukb₀, rfl⟩
  rcases extract hubk with ⟨ubk₀, hubk₀, rfl⟩
  rcases reverses_of_embedGen hf hadj hrev with ⟨r₁, r₂, hrev₀, rfl, rfl⟩
  rcases hCube (fun h ↦ hab (congrArg _ h)) (fun h ↦ hak (congrArg _ h))
    (fun h ↦ hbk (congrArg _ h)) huak₀ huka₀ hukb₀ hubk₀ hrev₀ with
    ⟨uab₀, uba₀, q₃₀, huab₀, huba₀, h1, h2⟩
  rw [sbComplementPresentation_comp] at huab₀ huba₀
  refine ⟨uab₀.map (embedGen f), uba₀.map (embedGen f), embedPresented hf hadj q₃₀,
    ?_, ?_, ?_, ?_⟩
  · rw [sbComp_embedGen hf hadj, huab₀]; rfl
  · rw [sbComp_embedGen hf hadj, huba₀]; rfl
  · have h1' := congrArg (embedPresented hf hadj) h1
    simpa [map_mul, embedPresented_ofWord, List.map_append] using h1'
  · have h2' := congrArg (embedPresented hf hadj) h2
    simpa [map_mul, embedPresented_ofWord, List.map_append] using h2'

private def stepOpt (n : ℕ) : List (Bool × Gen n) → Option (List (Bool × Gen n))
  | (false, a) :: (true, b) :: rest =>
      match sbComp n a b, sbComp n b a with
      | some u, some v => some (u.map (true, ·) ++ v.reverse.map (false, ·) ++ rest)
      | _, _ => none
  | x :: rest => (stepOpt n rest).map (x :: ·)
  | [] => none

private lemma revStep_of_stepOpt {n : ℕ} {w w' : List (Bool × Gen n)} (h : stepOpt n w = some w') :
    (sbComplementPresentation n).RevStep w w' := by
  induction w generalizing w' with
  | nil => simp [stepOpt] at h
  | cons x rest ih =>
    rcases x with ⟨sx, gx⟩
    cases sx with
    | true =>
      simp only [stepOpt, Option.map_eq_some_iff] at h
      rcases h with ⟨rest', hrest', rfl⟩
      simpa using revStep_append_left [(true, gx)] (ih hrest')
    | false =>
      cases rest with
      | nil => simp [stepOpt] at h
      | cons y rest₂ =>
        rcases y with ⟨sy, gy⟩
        cases sy with
        | true =>
          simp only [stepOpt] at h
          cases hu : sbComp n gx gy with
          | none => rw [hu] at h; cases h
          | some u =>
            cases hv : sbComp n gy gx with
            | none => rw [hu, hv] at h; cases h
            | some v =>
              rw [hu, hv] at h
              injection h with hw'
              subst hw'
              simpa using ComplementPresentation.RevStep.mk [] rest₂ gx gy u v hu hv
        | false =>
          simp only [stepOpt, Option.map_eq_some_iff] at h
          rcases h with ⟨rest', hrest', rfl⟩
          simpa using revStep_append_left [(false, gx)] (ih hrest')

private def runSteps (n : ℕ) : ℕ → List (Bool × Gen n) → List (Bool × Gen n)
  | 0, w => w
  | k + 1, w =>
      match stepOpt n w with
      | some w' => runSteps n k w'
      | none => w

private lemma reflTransGen_revStep_runSteps (n k : ℕ) (w : List (Bool × Gen n)) :
    Relation.ReflTransGen (sbComplementPresentation n).RevStep w (runSteps n k w) := by
  induction k generalizing w with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [runSteps]
    cases hs : stepOpt n w with
    | none => exact Relation.ReflTransGen.refl
    | some w' => exact Relation.ReflTransGen.head (revStep_of_stepOpt hs) (ih w')

private def hasDeadPeakAux (n : ℕ) : Bool → Gen n → List (Bool × Gen n) → Bool
  | _, _, [] => false
  | false, a, (true, b) :: rest =>
      if (sbComp n a b).isNone then true else hasDeadPeakAux n true b rest
  | _, _, (sgn, b) :: rest => hasDeadPeakAux n sgn b rest

private def hasDeadPeakBool (n : ℕ) : List (Bool × Gen n) → Bool
  | [] => false
  | (sgn, a) :: rest => hasDeadPeakAux n sgn a rest

private lemma hasDeadPeak_of_hasDeadPeakAux {n : ℕ} (sgn : Bool) (a : Gen n)
    (rest : List (Bool × Gen n)) (h : hasDeadPeakAux n sgn a rest = true) :
    HasDeadPeak (sbComplementPresentation n) ((sgn, a) :: rest) := by
  induction rest generalizing sgn a with
  | nil => simp [hasDeadPeakAux] at h
  | cons hd tl ih =>
    rcases hd with ⟨sb, b⟩
    cases sgn with
    | true =>
      simp only [hasDeadPeakAux] at h
      rcases ih sb b h with ⟨pre, suf, x, y, heq, hn⟩
      exact ⟨(true, a) :: pre, suf, x, y, by simp [heq], hn⟩
    | false =>
      cases sb with
      | false =>
        simp only [hasDeadPeakAux] at h
        rcases ih false b h with ⟨pre, suf, x, y, heq, hn⟩
        exact ⟨(false, a) :: pre, suf, x, y, by simp [heq], hn⟩
      | true =>
        simp only [hasDeadPeakAux] at h
        split_ifs at h with hnone
        · exact ⟨[], tl, a, b, rfl, Option.isNone_iff_eq_none.mp hnone⟩
        · rcases ih true b h with ⟨pre, suf, x, y, heq, hn⟩
          exact ⟨(false, a) :: pre, suf, x, y, by simp [heq], hn⟩

private lemma hasDeadPeak_of_hasDeadPeakBool {n : ℕ} {w : List (Bool × Gen n)}
    (h : hasDeadPeakBool n w = true) :
    HasDeadPeak (sbComplementPresentation n) w := by
  cases w with
  | nil => simp [hasDeadPeakBool] at h
  | cons hd rest =>
    rcases hd with ⟨sgn, a⟩
    exact hasDeadPeak_of_hasDeadPeakAux sgn a rest h

private def splitPosInv {n : ℕ} : List (Bool × Gen n) → Option (List (Gen n) × List (Gen n))
  | [] => some ([], [])
  | (true, a) :: rest =>
      match splitPosInv rest with
      | some (r₁, r₂) => some (a :: r₁, r₂)
      | none => none
  | (false, b) :: rest =>
      if rest.all (fun p ↦ !p.1) then
        some ([], (rest.map Prod.snd).reverse ++ [b])
      else none

private lemma map_false_snd_of_all_not {S : Type*} {l : List (Bool × S)}
    (h : l.all (fun p ↦ !p.1) = true) :
    l.map (fun p ↦ (false, p.2)) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨sgn, g⟩
    cases sgn
    · simp only [List.all_cons, Bool.not_false, Bool.true_and] at h
      simp [ih h]
    · simp at h

private lemma splitPosInv_sound {n : ℕ} {w : List (Bool × Gen n)} {r₁ r₂ : List (Gen n)}
    (h : splitPosInv w = some (r₁, r₂)) :
    w = r₁.map (true, ·) ++ r₂.reverse.map (false, ·) := by
  induction w generalizing r₁ r₂ with
  | nil =>
    simp only [splitPosInv, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨sgn, g⟩
    cases sgn with
    | true =>
      simp only [splitPosInv] at h
      cases hs : splitPosInv tl with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        injection h with hp
        injection hp with hr1 hr2
        subst hr1; subst hr2
        simp [ih hs]
    | false =>
      simp only [splitPosInv] at h
      split_ifs at h with hall
      injection h with hp
      injection hp with hr1 hr2
      subst hr1; subst hr2
      have hmap : List.map (fun x ↦ (false, x)) (List.map Prod.snd tl) = tl := by
        simpa [Function.comp_def] using map_false_snd_of_all_not hall
      simp [hmap]

private def adjPair (n : ℕ) (a b : Gen n) : List (List (Gen n)) :=
  match sbComp n a b with
  | some [b'] => if b' == b then [[b, a]] else []
  | _ => []

private def adjTriple (n : ℕ) : Gen n → Gen n → Gen n → List (List (Gen n))
  | .sigma i, .sigma j, .sigma i' =>
      if i == i' && ((i : ℕ) + 1 == j || (j : ℕ) + 1 == i) then
        [[.sigma j, .sigma i, .sigma j]]
      else []
  | .sing i, .sigma j, .sigma i' =>
      if i == i' && ((i : ℕ) + 1 == j || (j : ℕ) + 1 == i) then
        [[.sigma j, .sigma i, .sing j]]
      else []
  | .sigma i, .sigma j, .sing i' =>
      if i == i' && ((i : ℕ) + 1 == j || (j : ℕ) + 1 == i) then
        [[.sing j, .sigma i, .sigma j]]
      else []
  | _, _, _ => []

private def neighbors (n : ℕ) : List (Gen n) → List (List (Gen n))
  | [] => []
  | [_] => []
  | [a, b] => adjPair n a b
  | a :: b :: c :: rest =>
      (adjPair n a b).map (· ++ c :: rest) ++
      (adjTriple n a b c).map (· ++ rest) ++
      (neighbors n (b :: c :: rest)).map (a :: ·)

private lemma ofWord_mem_adjPair {n : ℕ} {a b : Gen n} {u : List (Gen n)}
    (h : u ∈ adjPair n a b) : ofWord u = ofWord [a, b] := by
  simp only [adjPair] at h
  cases hcomp : sbComp n a b with
  | none => rw [hcomp] at h; cases h
  | some l =>
    rw [hcomp] at h
    cases l with
    | nil => cases h
    | cons b' tl =>
      cases tl with
      | cons _ _ => cases h
      | nil =>
        simp only [List.mem_ite_nil_right, List.mem_singleton, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        have hba := (sbComp_singleton_eq hcomp).2
        have heq := congrArg (sbComplementEquiv n)
          ((sbComplementPresentation n).gen_mul_ofWord_comp hcomp hba)
        simpa [map_mul, sbComplementEquiv_gen, sbComplementEquiv_ofWord, ofWord_cons] using heq.symm

private lemma ofWord_mem_adjTriple {n : ℕ} {a b c : Gen n} {u : List (Gen n)}
    (h : u ∈ adjTriple n a b c) : ofWord u = ofWord [a, b, c] := by
  rcases a with i | i <;> rcases b with j | j <;> rcases c with i' | i' <;>
    simp only [adjTriple, List.not_mem_nil] at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.mem_ite_nil_right,
      List.mem_singleton] at h
    rcases h with ⟨⟨rfl, hadj⟩, rfl⟩
    simpa [ofWord_cons, ofGen_sigma, mul_assoc] using (sigma_braid (n := n) hadj).symm
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.mem_ite_nil_right,
      List.mem_singleton] at h
    rcases h with ⟨⟨rfl, hadj⟩, rfl⟩
    simp only [ofWord_cons, ofWord_nil, mul_one, ofGen_sigma, ofGen_sing, ← mul_assoc]
    rcases hadj with h1 | h2
    · exact (sigma_sigma_sing (n := n) h1).symm
    · exact (sigma_succ_sigma_sing (n := n) h2).symm
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.mem_ite_nil_right,
      List.mem_singleton] at h
    rcases h with ⟨⟨rfl, hadj⟩, rfl⟩
    simp only [ofWord_cons, ofWord_nil, mul_one, ofGen_sigma, ofGen_sing, ← mul_assoc]
    rcases hadj with h1 | h2
    · exact sigma_succ_sigma_sing (n := n) h1
    · exact sigma_sigma_sing (n := n) h2

private lemma ofWord_mem_neighbors {n : ℕ} {w w' : List (Gen n)} (h : w' ∈ neighbors n w) :
    ofWord w' = ofWord w := by
  match w with
  | [] => simp [neighbors] at h
  | [_] => simp [neighbors] at h
  | [a, b] => exact ofWord_mem_adjPair h
  | a :: b :: c :: rest =>
    simp only [neighbors, List.mem_append, List.mem_map] at h
    rcases h with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨tail, htail, rfl⟩
    · have hu' := ofWord_mem_adjPair hu
      simp only [ofWord_append, ofWord_cons, ofWord_nil, mul_one] at hu' ⊢
      rw [hu', mul_assoc]
    · have hu' := ofWord_mem_adjTriple hu
      simp only [ofWord_append, ofWord_cons, ofWord_nil, mul_one] at hu' ⊢
      rw [hu', mul_assoc, mul_assoc]
    · have ht' := ofWord_mem_neighbors htail
      rw [ofWord_cons, ht', ← ofWord_cons]

private def bfs (n : ℕ) : ℕ → List (List (Gen n)) → List (List (Gen n))
  | 0, ws => ws
  | d + 1, ws =>
      let next := ws ++ (ws.flatMap (neighbors n)).filter (fun y ↦ !ws.contains y)
      bfs n d next

private lemma ofWord_mem_bfs (n d : ℕ) {ws : List (List (Gen n))} {w' : List (Gen n)}
    (hall : ∀ u ∈ ws, ∀ z ∈ ws, ofWord u = ofWord z)
    (hmem : w' ∈ bfs n d ws) {w₀ : List (Gen n)} (hw₀ : w₀ ∈ ws) :
    ofWord w' = ofWord w₀ := by
  induction d generalizing ws with
  | zero => exact hall w' hmem w₀ hw₀
  | succ d ih =>
    simp only [bfs] at hmem
    let next := ws ++ (ws.flatMap (neighbors n)).filter (fun y ↦ !ws.contains y)
    have hnext_eq : ∀ u ∈ next, ofWord u = ofWord w₀ := by
      intro u hu
      simp only [next, List.mem_append, List.mem_filter, List.mem_flatMap] at hu
      rcases hu with hu | ⟨⟨v, hv, huv⟩, _⟩
      · exact hall u hu w₀ hw₀
      · exact (ofWord_mem_neighbors huv).trans (hall v hv w₀ hw₀)
    exact ih (fun u hu z hz ↦ (hnext_eq u hu).trans (hnext_eq z hz).symm)
      hmem (List.mem_append_left _ hw₀)

private def checkTriple (n : ℕ) (a k b : Gen n) : Bool :=
  if a == b || a == k || b == k then true
  else
    match sbComp n a k, sbComp n k a, sbComp n k b, sbComp n b k with
    | some uak, some uka, some ukb, some ubk =>
        let w := runSteps n 5 (uka.reverse.map (false, ·) ++ ukb.map (true, ·))
        if hasDeadPeakBool n w then true
        else
          match splitPosInv w, sbComp n a b, sbComp n b a with
          | some (r₁, r₂), some uab, some uba =>
              let c1 := bfs n 4 [uak ++ r₁]
              let c2 := bfs n 4 [ubk ++ r₂]
              c1.any fun cur ↦
                cur.take uab.length == uab && c2.contains (uba ++ cur.drop uab.length)
          | _, _, _ => false
    | _, _, _, _ => true

private lemma cubeCondition_of_checkTriple (n : ℕ)
    (hall : ∀ a k b : Gen n, checkTriple n a k b = true) :
    (sbComplementPresentation n).SatisfiesCubeCondition := by
  intro a k b uak uka ukb ubk q₁ q₂ hab hak hbk huak huka hukb hubk hrev
  rw [sbComplementPresentation_comp] at huak huka hukb hubk
  have hchk := hall a k b
  have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
  have hne2 : (a == k) = false := beq_eq_false_iff_ne.mpr hak
  have hne3 : (b == k) = false := beq_eq_false_iff_ne.mpr hbk
  simp only [checkTriple, hne1, hne2, hne3, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, huak, huka, hukb, hubk] at hchk
  have hreach := reflTransGen_revStep_runSteps n 5 (uka.reverse.map (false, ·) ++ ukb.map (true, ·))
  cases hdead : hasDeadPeakBool n (runSteps n 5 (uka.reverse.map (false, ·) ++ ukb.map (true, ·)))
  · rw [hdead] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases hsplit : splitPosInv (runSteps n 5 (uka.reverse.map (false, ·) ++ ukb.map (true, ·))) with
    | none => rw [hsplit] at hchk; cases hchk
    | some r =>
      rcases r with ⟨r₁, r₂⟩
      rw [hsplit] at hchk
      cases hab_c : sbComp n a b with
      | none => rw [hab_c] at hchk; cases hchk
      | some uab =>
        cases hba_c : sbComp n b a with
        | none => rw [hab_c, hba_c] at hchk; cases hchk
        | some uba =>
          rw [hab_c, hba_c] at hchk
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hchk
          rcases hchk with ⟨cur, hcur_mem, htake, hdrop_mem⟩
          have hw_term := splitPosInv_sound hsplit
          have hrev_r : (sbComplementPresentation n).Reverses uka ukb r₁ r₂ := by
            rw [ComplementPresentation.reverses_def, ← hw_term]
            exact hreach
          rcases reverses_unique hrev_r hrev with ⟨rfl, rfl⟩
          have hcur_eq : cur = uab ++ cur.drop uab.length := by
            conv_lhs => rw [← List.take_append_drop uab.length cur, htake]
          have h1_pos : ofWord (uak ++ q₁) = ofWord (uab ++ cur.drop uab.length) := by
            have := ofWord_mem_bfs n 4 (ws := [uak ++ q₁])
              (fun u hu z hz ↦ by simp only [List.mem_singleton] at hu hz; rw [hu, hz])
              hcur_mem List.mem_cons_self
            rw [← hcur_eq]
            exact this.symm
          have h2_pos : ofWord (ubk ++ q₂) = ofWord (uba ++ cur.drop uab.length) := by
            have := ofWord_mem_bfs n 4 (ws := [ubk ++ q₂])
              (fun u hu z hz ↦ by simp only [List.mem_singleton] at hu hz; rw [hu, hz])
              hdrop_mem List.mem_cons_self
            exact this.symm
          refine ⟨uab, uba, (sbComplementPresentation n).ofWord (cur.drop uab.length),
            hab_c, hba_c, ?_, ?_⟩
          · apply (sbComplementEquiv n).injective
            simpa [map_mul, sbComplementEquiv_ofWord, ofWord_append] using h1_pos
          · apply (sbComplementEquiv n).injective
            simpa [map_mul, sbComplementEquiv_ofWord, ofWord_append] using h2_pos
  · exact (not_reverses_of_deadPeak hreach (hasDeadPeak_of_hasDeadPeakBool hdead) hrev).elim

private lemma checkTriple3_all : ∀ a k b : Gen 3, checkTriple 3 a k b = true := by decide

private lemma checkTriple4_all : ∀ a k b : Gen 4, checkTriple 4 a k b = true := by decide

/-- **Dehornoy's cube condition for $SB_n^+$**: for every $n \in \mathbb{N}$, the canonical
complemented presentation `sbComplementPresentation n` satisfies the cube condition. -/
theorem sbComplementPresentation_cubeCondition (n : ℕ) :
    (sbComplementPresentation n).SatisfiesCubeCondition := by
  intro a k b uak uka ukb ubk q₁ q₂ hab hak hbk huak huka hukb hubk hrev
  by_cases h_ak_bk :
      (genIdx a + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx a) ∧
      (genIdx b + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx b)
  · rcases sbComp_comm_of_far a k h_ak_bk.1 with ⟨hak_c, hka_c⟩
    rcases sbComp_comm_of_far k b h_ak_bk.2.symm with ⟨hkb_c, hbk_c⟩
    exact cube_of_comm_k huak huka hukb hubk hka_c hak_c hkb_c hbk_c hrev
  by_cases h_far_a :
      (genIdx a + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx a) ∧
      (genIdx a + 2 ≤ genIdx b ∨ genIdx b + 2 ≤ genIdx a)
  · exact cube_of_far_a huak huka hukb hubk h_far_a.1 h_far_a.2 hrev
  by_cases h_far_b :
      (genIdx b + 2 ≤ genIdx k ∨ genIdx k + 2 ≤ genIdx b) ∧
      (genIdx b + 2 ≤ genIdx a ∨ genIdx a + 2 ≤ genIdx b)
  · exact cube_of_far_b huak huka hukb hubk h_far_b.1 h_far_b.2 hrev
  have h_n_ge_3 : 3 ≤ n := by
    by_contra hn
    have hn_sub : n - 1 ≤ 1 := by omega
    have hsub : Subsingleton (Fin (n - 1)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    rcases a with ia | ia <;> rcases k with ik | ik <;> rcases b with ib | ib
    · exact hab (congrArg Gen.sigma (Subsingleton.elim ia ib))
    · exact hak (congrArg Gen.sigma (Subsingleton.elim ia ik))
    · exact hab (congrArg Gen.sigma (Subsingleton.elim ia ib))
    · exact hbk (congrArg Gen.sing (Subsingleton.elim ib ik))
    · exact hbk (congrArg Gen.sigma (Subsingleton.elim ib ik))
    · exact hab (congrArg Gen.sing (Subsingleton.elim ia ib))
    · exact hak (congrArg Gen.sing (Subsingleton.elim ia ik))
    · exact hab (congrArg Gen.sing (Subsingleton.elim ia ib))
  by_cases hn3 : n = 3
  · subst hn3
    exact cubeCondition_of_checkTriple 3 checkTriple3_all
      hab hak hbk huak huka hukb hubk hrev
  · have hn4 : 4 ≤ n := by omega
    have ha_lt := genIdx_lt a
    have hk_lt := genIdx_lt k
    have hb_lt := genIdx_lt b
    have hspan : max (genIdx a) (max (genIdx k) (genIdx b)) -
        min (genIdx a) (min (genIdx k) (genIdx b)) ≤ 2 := by omega
    let m := min (min (genIdx a) (min (genIdx k) (genIdx b))) (n - 4)
    have hm_bound : m + 2 < n - 1 := by omega
    let f : Fin (4 - 1) → Fin (n - 1) := fun j ↦ ⟨m + j.val, by omega⟩
    have hf : Function.Injective f := fun i j h ↦ Fin.ext (by
      have hv : m + i.val = m + j.val := by injection h
      omega)
    have hadj : ∀ i j : Fin (4 - 1), (f i : ℕ) + 1 = f j ↔ (i : ℕ) + 1 = j := fun i j ↦ by
      simp only [f]
      omega
    have hlift_gen : ∀ g : Gen n, m ≤ genIdx g → genIdx g ≤ m + 2 →
        ∃ g₀ : Gen 4, embedGen f g₀ = g := by
      intro g hlo hhi
      cases g with
      | sigma i =>
        have hi_lt : i.val - m < 3 := by simp [genIdx] at hhi; omega
        refine ⟨.sigma ⟨i.val - m, hi_lt⟩, ?_⟩
        simp only [embedGen, Gen.sigma.injEq]
        ext
        dsimp [f]
        simp only [genIdx] at hlo
        omega
      | sing i =>
        have hi_lt : i.val - m < 3 := by simp [genIdx] at hhi; omega
        refine ⟨.sing ⟨i.val - m, hi_lt⟩, ?_⟩
        simp only [embedGen, Gen.sing.injEq]
        ext
        dsimp [f]
        simp only [genIdx] at hlo
        omega
    obtain ⟨a₀, ha₀⟩ := hlift_gen a (by omega) (by omega)
    obtain ⟨k₀, hk₀⟩ := hlift_gen k (by omega) (by omega)
    obtain ⟨b₀, hb₀⟩ := hlift_gen b (by omega) (by omega)
    have hab' : embedGen f a₀ ≠ embedGen f b₀ := by rwa [ha₀, hb₀]
    have hak' : embedGen f a₀ ≠ embedGen f k₀ := by rwa [ha₀, hk₀]
    have hbk' : embedGen f b₀ ≠ embedGen f k₀ := by rwa [hb₀, hk₀]
    rw [← ha₀] at huak huka ⊢
    rw [← hk₀] at huak huka hukb hubk
    rw [← hb₀] at hukb hubk ⊢
    exact cube_of_embedGen hf hadj (cubeCondition_of_checkTriple 4 checkTriple4_all)
      hab' hak' hbk' huak huka hukb hubk hrev

end CubeConditionAllN

end Papers.arxiv_2311_00881
