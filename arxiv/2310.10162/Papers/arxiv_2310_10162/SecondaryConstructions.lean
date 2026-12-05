module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.Defs

/-!
# Secondary Constructions of $(\mathcal{A}_m)$ Permutations and Generalized Dual Bent Condition

This module formalizes Section 2 (together with Theorem 1.1 from Section 1.2) of Polujan, Pasalic,
Kudin, and Zhang, *Bent functions satisfying the dual bent condition and permutations with the
$(\mathcal{A}_m)$ property* (`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»`
under standard Lean axioms:

1. **Piecewise permutations and their inverses**
   (Lemma 2): `piecewisePerm` constructs the permutation
   $\pi(y, y_{m+1}) = (y_{m+1} \sigma_1(y) + (1 + y_{m+1}) \sigma_2(y), y_{m+1})$ on
   $\mathbb{F}_2^{m+1}$ from two permutations $\sigma_1, \sigma_2$ of $\mathbb{F}_2^m$, and
   `piecewisePerm_symm` proves that its inverse has the symmetric piecewise formula in terms of
   $\sigma_1^{-1}$ and $\sigma_2^{-1}$.
2. **Recursive $(\mathcal{A}_{m+1})$ and $(\mathcal{A}_{m+k})$ constructions**
   (Proposition 1 and Remark 2):
   `hasAmProperty_piecewisePerm` and its $k$-step iteration `hasAmProperty_iterPiecewise`.
3. **Generalized dual bent condition for Maiorana–McFarland functions**
   (Theorem 2.1 and Theorem 1.1):
   `isBentZMod2_concat4_equalMMForm_of_sum_eq_one` (coordinate version),
   `isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one` (finite-field trace version), and
   `isBentZMod2_concat4_maioranaMcFarlandField_zero_shift` (Theorem 1.1, where $s = 0$ and
   $f_4 = f_1 + f_2 + f_3$).
4. **Recursive secondary construction of bent 4-concatenations**
   (Proposition 2):
   `piecewiseBoolFun`, `sum_piecewiseBoolFun_piecewisePerm_symm`, and
   `isBentZMod2_piecewise_equalMMForm_and_concat4`.

## Main declarations

- `Papers.«arxiv-2310.10162».splitLastOne`, `Papers.«arxiv-2310.10162».piecewiseMap`,
  `Papers.«arxiv-2310.10162».piecewisePerm`,
  `Papers.«arxiv-2310.10162».piecewisePerm_symm`: Lemma 2.
- `Papers.«arxiv-2310.10162».hasAmProperty_piecewisePerm`,
  `Papers.«arxiv-2310.10162».iterPiecewisePerm`,
  `Papers.«arxiv-2310.10162».hasAmProperty_iterPiecewise`: Proposition 1 and Remark 2.
- `Papers.«arxiv-2310.10162».isBentZMod2_concat4_equalMMForm_of_sum_eq_one`,
  `Papers.«arxiv-2310.10162».isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one`,
  `Papers.«arxiv-2310.10162».isBentZMod2_concat4_maioranaMcFarlandField_zero_shift`: Theorem 2.1 and
  Theorem 1.1.
- `Papers.«arxiv-2310.10162».piecewiseBoolFun`,
  `Papers.«arxiv-2310.10162».sum_piecewiseBoolFun_piecewisePerm_symm`,
  `Papers.«arxiv-2310.10162».isBentZMod2_piecewise_equalMMForm_and_concat4`: Proposition 2.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 1.2, Theorem 1.1:
  `isBentZMod2_concat4_maioranaMcFarlandField_zero_shift`.
- Section 2.1, Lemma 2: `piecewisePerm`,
  `piecewisePerm_symm`.
- Section 2.1, Proposition 1:
  `hasAmProperty_piecewisePerm`.
- Section 2.2, Theorem 2.1:
  `isBentZMod2_concat4_equalMMForm_of_sum_eq_one`,
  `isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one`.
- Section 2.2, Proposition 2 and Remark 2:
  `sum_piecewiseBoolFun_piecewisePerm_symm`,
  `isBentZMod2_piecewise_equalMMForm_and_concat4`, `hasAmProperty_iterPiecewise`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction

/-! ### 1. Piecewise Permutations and Recursive $(\mathcal{A}_{m+1})$ Construction -/

section PiecewisePerm

/-- Split $\mathbb{F}_2^{m+1}$ into $\mathbb{F}_2^m \times \mathbb{F}_2$ by separating the last
coordinate $y_{m+1}$. -/
def splitLastOne (m : ℕ) :
    (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) × ZMod 2 where
  toFun z := (Fin.init z, z (Fin.last m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := Prod.ext (by ext i; simp) (by simp)

@[simp, grind =]
lemma splitLastOne_apply (m : ℕ) (z : Fin (m + 1) → ZMod 2) :
    splitLastOne m z = (Fin.init z, z (Fin.last m)) := by rfl

/-- Unfolding of `(splitLastOne m).symm` into `Fin.snoc`. Kept untagged to avoid `simpNF` overlap
with `piecewiseMap_snoc_*` and `LinearEquiv.apply_symm_apply`. -/
lemma splitLastOne_symm_apply (m : ℕ) (y : Fin m → ZMod 2) (t : ZMod 2) :
    (splitLastOne m).symm (y, t) = Fin.snoc y t := by rfl

/-- Underlying piecewise mapping $\pi(y, y_{m+1}) = (y_{m+1} \sigma_1(y) + (1 + y_{m+1})
\sigma_2(y), y_{m+1})$ on $\mathbb{F}_2^{m+1}$ built from two self-maps of $\mathbb{F}_2^m$. -/
def piecewiseMap {m : ℕ} (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (z : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  let p := splitLastOne m z
  (splitLastOne m).symm (p.2 • σ₁ p.1 + (1 + p.2) • σ₂ p.1, p.2)

/-- Definitional unfolding of `piecewiseMap`. -/
lemma piecewiseMap_def {m : ℕ} (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (z : Fin (m + 1) → ZMod 2) :
    piecewiseMap σ₁ σ₂ z =
      let p := splitLastOne m z
      (splitLastOne m).symm (p.2 • σ₁ p.1 + (1 + p.2) • σ₂ p.1, p.2) := by rfl

@[simp, grind =]
lemma piecewiseMap_snoc_zero {m : ℕ} (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (y : Fin m → ZMod 2) :
    piecewiseMap σ₁ σ₂ (Fin.snoc y 0) = Fin.snoc (σ₂ y) 0 := by
  simp [piecewiseMap_def, splitLastOne_symm_apply, Fin.init_snoc, Fin.snoc_last]

@[simp, grind =]
lemma piecewiseMap_snoc_one {m : ℕ} (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (y : Fin m → ZMod 2) :
    piecewiseMap σ₁ σ₂ (Fin.snoc y 1) = Fin.snoc (σ₁ y) 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp [piecewiseMap_def, splitLastOne_symm_apply, Fin.init_snoc, Fin.snoc_last, h11]

/-- For any two permutations $\sigma_1, \sigma_2$ of $\mathbb{F}_2^m$, the piecewise mapping
$\pi(y, y_{m+1}) = (y_{m+1} \sigma_1(y) + (1 + y_{m+1}) \sigma_2(y), y_{m+1})$ is a permutation of
$\mathbb{F}_2^{m+1}$ whose inverse is given by
$\rho(y, y_{m+1}) = (y_{m+1} \sigma_1^{-1}(y) + (1 + y_{m+1}) \sigma_2^{-1}(y), y_{m+1})$. -/
def piecewisePerm {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m → ZMod 2)) :
    Equiv.Perm (Fin (m + 1) → ZMod 2) where
  toFun := piecewiseMap σ₁ σ₂
  invFun := piecewiseMap σ₁.symm σ₂.symm
  left_inv z := by
    rw [← Fin.snoc_init_self z]
    generalize z (Fin.last m) = t
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl <;> simp
  right_inv z := by
    rw [← Fin.snoc_init_self z]
    generalize z (Fin.last m) = t
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl <;> simp

@[simp, grind =]
lemma piecewisePerm_apply {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m → ZMod 2))
    (z : Fin (m + 1) → ZMod 2) :
    piecewisePerm σ₁ σ₂ z = piecewiseMap σ₁ σ₂ z := by rfl

/-- The inverse of `piecewisePerm σ₁ σ₂` is `piecewisePerm σ₁.symm σ₂.symm`. -/
@[simp, grind =]
theorem piecewisePerm_symm {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m → ZMod 2)) :
    (piecewisePerm σ₁ σ₂).symm = piecewisePerm σ₁.symm σ₂.symm := by rfl

private lemma snoc_add_three_one {m : ℕ} (a b c : Fin m → ZMod 2) :
    (Fin.snoc (a + b + c) 1 : Fin (m + 1) → ZMod 2) =
      (Fin.snoc a 1 : Fin (m + 1) → ZMod 2) +
        (Fin.snoc b 1 : Fin (m + 1) → ZMod 2) +
        (Fin.snoc c 1 : Fin (m + 1) → ZMod 2) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ by simp) i
  simp only [Pi.add_apply, Fin.snoc_last]
  decide

private lemma snoc_add_three_zero {m : ℕ} (a b c : Fin m → ZMod 2) :
    (Fin.snoc (a + b + c) 0 : Fin (m + 1) → ZMod 2) =
      (Fin.snoc a 0 : Fin (m + 1) → ZMod 2) +
        (Fin.snoc b 0 : Fin (m + 1) → ZMod 2) +
        (Fin.snoc c 0 : Fin (m + 1) → ZMod 2) := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- If permutations $\pi_1, \pi_2, \pi_3$ and $\sigma_1, \sigma_2, \sigma_3$ on $\mathbb{F}_2^m$
satisfy the $(\mathcal{A}_m)$ property, then the piecewise permutations
$\phi_i = \mathrm{piecewisePerm}\,\pi_i\,\sigma_i$ ($i = 1, 2, 3$) on $\mathbb{F}_2^{m+1}$ satisfy
the $(\mathcal{A}_{m+1})$ property, with $\phi_4 = \mathrm{piecewisePerm}\,\pi_4\,\sigma_4$. -/
theorem hasAmProperty_piecewisePerm {m : ℕ}
    {π₁ π₂ π₃ σ₁ σ₂ σ₃ : Equiv.Perm (Fin m → ZMod 2)}
    (hπ : HasAmProperty π₁ π₂ π₃) (hσ : HasAmProperty σ₁ σ₂ σ₃) :
    HasAmProperty (piecewisePerm π₁ σ₁) (piecewisePerm π₂ σ₂) (piecewisePerm π₃ σ₃) := by
  refine ⟨piecewisePerm hπ.pi4 hσ.pi4, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← Fin.snoc_init_self z]
    generalize z (Fin.last m) = t
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl
    · simp only [piecewisePerm_apply, piecewiseMap_snoc_zero, hσ.pi4_apply]
      exact snoc_add_three_zero _ _ _
    · simp only [piecewisePerm_apply, piecewiseMap_snoc_one, hπ.pi4_apply]
      exact snoc_add_three_one _ _ _
  · rw [← Fin.snoc_init_self z]
    generalize z (Fin.last m) = t
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl
    · simp only [piecewisePerm_symm, piecewisePerm_apply, piecewiseMap_snoc_zero,
        hσ.pi4_symm_apply]
      exact snoc_add_three_zero _ _ _
    · simp only [piecewisePerm_symm, piecewisePerm_apply, piecewiseMap_snoc_one,
        hπ.pi4_symm_apply]
      exact snoc_add_three_one _ _ _

/-- Iterated $k$-step piecewise extension of a permutation $\pi$ of $\mathbb{F}_2^m$ to
$\mathbb{F}_2^{m+k}$. -/
def iterPiecewisePerm {m : ℕ} (π : Equiv.Perm (Fin m → ZMod 2)) :
    (k : ℕ) → Equiv.Perm (Fin (m + k) → ZMod 2)
  | 0 => π
  | k + 1 => piecewisePerm (iterPiecewisePerm π k) (iterPiecewisePerm π k)

@[simp, grind =]
lemma iterPiecewisePerm_zero {m : ℕ} (π : Equiv.Perm (Fin m → ZMod 2)) :
    iterPiecewisePerm π 0 = π := by rfl

@[simp, grind =]
lemma iterPiecewisePerm_succ {m : ℕ} (π : Equiv.Perm (Fin m → ZMod 2)) (k : ℕ) :
    iterPiecewisePerm π (k + 1) =
      piecewisePerm (iterPiecewisePerm π k) (iterPiecewisePerm π k) := by rfl

/-- From any triple of permutations $\pi_1, \pi_2, \pi_3$ on $\mathbb{F}_2^m$ with the
$(\mathcal{A}_m)$ property and any $k \in \mathbb{N}$, iterating `piecewisePerm` yields
permutations on $\mathbb{F}_2^{m+k}$ satisfying $(\mathcal{A}_{m+k})$. -/
theorem hasAmProperty_iterPiecewise {m : ℕ}
    {π₁ π₂ π₃ : Equiv.Perm (Fin m → ZMod 2)} (hπ : HasAmProperty π₁ π₂ π₃) (k : ℕ) :
    HasAmProperty (iterPiecewisePerm π₁ k) (iterPiecewisePerm π₂ k) (iterPiecewisePerm π₃ k) := by
  induction k with
  | zero => exact hπ
  | succ k ih => exact hasAmProperty_piecewisePerm ih ih

end PiecewisePerm

/-! ### 2. Generalized Dual Bent Condition for Maiorana–McFarland Functions -/

section GeneralizedMMConcat

private lemma bentDualZMod2_equalMMForm_perm {m : ℕ} (π : Equiv.Perm (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) (α β : Fin m → ZMod 2) :
    bentDualZMod2 (equalMMForm π h) (equalBlockEquiv m (α, β)) =
      dotProduct β (π.symm α) + h (π.symm α) := by
  rw [bentDualZMod2_equalMMForm π.bijective]
  have hinv :
      (Equiv.ofBijective (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) π.bijective).symm α =
        π.symm α :=
    π.injective (by simp)
  rw [hinv]

/-- Let $\pi_1, \pi_2, \pi_3$ be permutations of $\mathbb{F}_2^m$ satisfying $(\mathcal{A}_m)$, let
$h_1, h_2, h_3, s \in \mathcal{B}_m$, and define $h_4 = h_1 + h_2 + h_3 + s$,
$f_i(x, y) = x \cdot \pi_i(y) + h_i(y)$ ($i = 1, 2, 3$), and
$f_4(x, y) = f_1(x, y) + f_2(x, y) + f_3(x, y) + s(y)$. If
$h_1(\pi_1^{-1}(u)) + h_2(\pi_2^{-1}(u)) + h_3(\pi_3^{-1}(u)) +
h_4((\pi_1 + \pi_2 + \pi_3)^{-1}(u)) = 1$ for all $u \in \mathbb{F}_2^m$, then $f_4$ is bent,
$f_1^* + f_2^* + f_3^* + f_4^* = 1$, and
$f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2(m+1)}$ is bent. -/
theorem isBentZMod2_concat4_equalMMForm_of_sum_eq_one {m : ℕ}
    {π₁ π₂ π₃ : Equiv.Perm (Fin m → ZMod 2)} (hAm : HasAmProperty π₁ π₂ π₃)
    (h₁ h₂ h₃ s : (Fin m → ZMod 2) → ZMod 2)
    (hcond : ∀ u : Fin m → ZMod 2,
      h₁ (π₁.symm u) + h₂ (π₂.symm u) + h₃ (π₃.symm u) +
        (h₁ + h₂ + h₃ + s) (hAm.pi4.symm u) = 1) :
    let f₁ := equalMMForm π₁ h₁
    let f₂ := equalMMForm π₂ h₂
    let f₃ := equalMMForm π₃ h₃
    let f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
      fun z ↦ f₁ z + f₂ z + f₃ z + s ((equalBlockEquiv m).symm z).2
    IsBentZMod2 f₄ ∧
      (∀ z, bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z +
        bentDualZMod2 f₄ z = 1) ∧
      IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) := by
  dsimp only
  let h₄ : (Fin m → ZMod 2) → ZMod 2 := h₁ + h₂ + h₃ + s
  have hf₄_eq :
      (fun z ↦ equalMMForm π₁ h₁ z + equalMMForm π₂ h₂ z +
        equalMMForm π₃ h₃ z + s ((equalBlockEquiv m).symm z).2) =
      equalMMForm hAm.pi4 h₄ := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv m).surjective z
    simp only [h₄, equalMMForm_equalBlockEquiv, LinearEquiv.symm_apply_apply,
      hAm.pi4_apply, dotProduct_add, Pi.add_apply]
    ring
  rw [hf₄_eq]
  have hb₁ : IsBentZMod2 (equalMMForm π₁ h₁) :=
    (isBentZMod2_equalMMForm_iff π₁ h₁).mpr π₁.bijective
  have hb₂ : IsBentZMod2 (equalMMForm π₂ h₂) :=
    (isBentZMod2_equalMMForm_iff π₂ h₂).mpr π₂.bijective
  have hb₃ : IsBentZMod2 (equalMMForm π₃ h₃) :=
    (isBentZMod2_equalMMForm_iff π₃ h₃).mpr π₃.bijective
  have hb₄ : IsBentZMod2 (equalMMForm hAm.pi4 h₄) :=
    (isBentZMod2_equalMMForm_iff hAm.pi4 h₄).mpr hAm.pi4.bijective
  have hdual : ∀ z : Fin (2 * m) → ZMod 2,
      bentDualZMod2 (equalMMForm π₁ h₁) z +
        bentDualZMod2 (equalMMForm π₂ h₂) z +
        bentDualZMod2 (equalMMForm π₃ h₃) z +
        bentDualZMod2 (equalMMForm hAm.pi4 h₄) z = 1 := by
    intro z
    obtain ⟨⟨u, v⟩, rfl⟩ := (equalBlockEquiv m).surjective z
    rw [bentDualZMod2_equalMMForm_perm, bentDualZMod2_equalMMForm_perm,
      bentDualZMod2_equalMMForm_perm, bentDualZMod2_equalMMForm_perm]
    have hlin :
        dotProduct v (π₁.symm u) + dotProduct v (π₂.symm u) +
            dotProduct v (π₃.symm u) + dotProduct v (hAm.pi4.symm u) = 0 := by
      rw [hAm.pi4_symm_apply, dotProduct_add, dotProduct_add]
      have h' : ∀ a b c : ZMod 2, a + b + c + (a + b + c) =
          (a + a) + (b + b) + (c + c) := fun _ _ _ ↦ by ring
      rw [h']
      simp [CharTwo.add_self_eq_zero]
    calc (dotProduct v (π₁.symm u) + h₁ (π₁.symm u)) +
          (dotProduct v (π₂.symm u) + h₂ (π₂.symm u)) +
          (dotProduct v (π₃.symm u) + h₃ (π₃.symm u)) +
          (dotProduct v (hAm.pi4.symm u) + h₄ (hAm.pi4.symm u))
        = (dotProduct v (π₁.symm u) + dotProduct v (π₂.symm u) +
            dotProduct v (π₃.symm u) + dotProduct v (hAm.pi4.symm u)) +
          (h₁ (π₁.symm u) + h₂ (π₂.symm u) + h₃ (π₃.symm u) + h₄ (hAm.pi4.symm u)) := by ring
      _ = 1 := by rw [hlin, zero_add]; exact hcond u
  exact ⟨hb₄, hdual, (isBentZMod2_concat4_iff hb₁ hb₂ hb₃ hb₄).mpr hdual⟩

/-- Finite-field trace version of the generalized Maiorana–McFarland dual-bent 4-concatenation
construction: for an $\mathbb{F}_2$-basis $B$ of $F$, permutations $\pi_1, \pi_2, \pi_3$ of $F$
satisfying $(\mathcal{A}_m)$, and Boolean functions $h_1, h_2, h_3, s : F \to \mathbb{F}_2$
satisfying $h_1(\pi_1^{-1}(x)) + h_2(\pi_2^{-1}(x)) + h_3(\pi_3^{-1}(x)) +
(h_1 + h_2 + h_3 + s)((\pi_1 + \pi_2 + \pi_3)^{-1}(x)) = 1$ for all $x \in F$, the fourth function
$f_4(x, y) = f_1(x, y) + f_2(x, y) + f_3(x, y) + s(y)$ is bent, $f_1, f_2, f_3, f_4$ satisfy the
dual bent condition, and $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ is bent. -/
theorem isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one {m : ℕ} {F : Type*}
    [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    {π₁ π₂ π₃ : Equiv.Perm F} (hAm : HasAmProperty π₁ π₂ π₃)
    (h₁ h₂ h₃ s : F → ZMod 2)
    (hcond : ∀ x : F,
      h₁ (π₁.symm x) + h₂ (π₂.symm x) + h₃ (π₃.symm x) +
        (h₁ + h₂ + h₃ + s) (hAm.pi4.symm x) = 1) :
    let f₁ := maioranaMcFarlandField B π₁ h₁
    let f₂ := maioranaMcFarlandField B π₂ h₂
    let f₃ := maioranaMcFarlandField B π₃ h₃
    let f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
      fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv m).symm z).2)
    IsBentZMod2 f₄ ∧
      (∀ z, bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z +
        bentDualZMod2 f₄ z = 1) ∧
      IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) := by
  dsimp only
  have : Finite F := B.equivFun.toEquiv.finite_iff.mpr inferInstance
  let _ : Fintype F := Fintype.ofFinite F
  have hAm' := hAm.toVecPerm B
  have hpi4_symm : ∀ u : Fin m → ZMod 2,
      hAm'.pi4.symm u = B.equivFun (hAm.pi4.symm ((traceDualLinearEquiv B).symm u)) := by
    intro u
    have hpi4_eq : hAm'.pi4 = fieldPermToVecPerm B hAm.pi4 := by
      ext y i
      rw [hAm'.pi4_apply]
      simp only [Pi.add_apply, fieldPermToVecPerm_apply, hAm.pi4_apply, map_add]
    rw [hpi4_eq, fieldPermToVecPerm_symm_apply]
  have hres := isBentZMod2_concat4_equalMMForm_of_sum_eq_one hAm'
    (fun y ↦ h₁ (B.equivFun.symm y))
    (fun y ↦ h₂ (B.equivFun.symm y))
    (fun y ↦ h₃ (B.equivFun.symm y))
    (fun y ↦ s (B.equivFun.symm y))
    (fun u ↦ by
      rw [hpi4_symm]
      simp only [fieldPermToVecPerm_symm_apply, Pi.add_apply, LinearEquiv.symm_apply_apply]
      exact hcond ((traceDualLinearEquiv B).symm u))
  dsimp only at hres
  have hmField : ∀ (π : Equiv.Perm F) (h : F → ZMod 2),
      maioranaMcFarlandField B π h =
        equalMMForm (fieldPermToVecPerm B π) (fun y ↦ h (B.equivFun.symm y)) := by
    intro π h
    rw [maioranaMcFarlandField_eq_equalMMForm B π h]
    congr 1
    funext y
    exact (fieldPermToVecPerm_apply B π y).symm
  rw [hmField π₁ h₁, hmField π₂ h₂, hmField π₃ h₃]
  exact hres

/-- Zero-shift specialization ($s = 0$, $f_4 = f_1 + f_2 + f_3$) of the Maiorana–McFarland
dual-bent 4-concatenation construction over a finite field $F$. -/
theorem isBentZMod2_concat4_maioranaMcFarlandField_zero_shift {m : ℕ} {F : Type*}
    [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    {π₁ π₂ π₃ : Equiv.Perm F} (hAm : HasAmProperty π₁ π₂ π₃)
    (h₁ h₂ h₃ : F → ZMod 2)
    (hcond : ∀ y : F,
      h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) +
        (h₁ + h₂ + h₃) (hAm.pi4.symm y) = 1) :
    let f₁ := maioranaMcFarlandField B π₁ h₁
    let f₂ := maioranaMcFarlandField B π₂ h₂
    let f₃ := maioranaMcFarlandField B π₃ h₃
    let f₄ := f₁ + f₂ + f₃
    (∀ z, bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z +
      bentDualZMod2 f₄ z = 1) ∧
      IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) := by
  dsimp only
  have hres := isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one B hAm h₁ h₂ h₃ 0
    (fun y ↦ by simpa using hcond y)
  dsimp only at hres
  have hf4 :
      (fun z ↦ maioranaMcFarlandField B π₁ h₁ z + maioranaMcFarlandField B π₂ h₂ z +
        maioranaMcFarlandField B π₃ h₃ z +
        (0 : F → ZMod 2) (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) =
      maioranaMcFarlandField B π₁ h₁ + maioranaMcFarlandField B π₂ h₂ +
        maioranaMcFarlandField B π₃ h₃ := by
    ext z; simp
  rw [hf4] at hres
  exact ⟨hres.2.1, hres.2.2⟩

end GeneralizedMMConcat

/-! ### 3. Recursive Extension of Dual-Bent Maiorana–McFarland Quadruples -/

section RecursiveExtension

/-- Piecewise Boolean function $h'(y, y_{m+1}) = y_{m+1} h(y) + (y_{m+1} + 1) g(y)$ on
$\mathbb{F}_2^{m+1}$ built from $h, g \in \mathcal{B}_m$. -/
def piecewiseBoolFun {m : ℕ} (h g : (Fin m → ZMod 2) → ZMod 2)
    (z : Fin (m + 1) → ZMod 2) : ZMod 2 :=
  let p := splitLastOne m z
  p.2 * h p.1 + (p.2 + 1) * g p.1

/-- Definitional unfolding of `piecewiseBoolFun`. -/
lemma piecewiseBoolFun_def {m : ℕ} (h g : (Fin m → ZMod 2) → ZMod 2)
    (z : Fin (m + 1) → ZMod 2) :
    piecewiseBoolFun h g z =
      (splitLastOne m z).2 * h (splitLastOne m z).1 +
        ((splitLastOne m z).2 + 1) * g (splitLastOne m z).1 := by rfl

@[simp, grind =]
lemma piecewiseBoolFun_snoc_zero {m : ℕ} (h g : (Fin m → ZMod 2) → ZMod 2)
    (y : Fin m → ZMod 2) :
    piecewiseBoolFun h g (Fin.snoc y 0) = g y := by
  simp [piecewiseBoolFun_def, Fin.init_snoc, Fin.snoc_last]

@[simp, grind =]
lemma piecewiseBoolFun_snoc_one {m : ℕ} (h g : (Fin m → ZMod 2) → ZMod 2)
    (y : Fin m → ZMod 2) :
    piecewiseBoolFun h g (Fin.snoc y 1) = h y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp [piecewiseBoolFun_def, Fin.init_snoc, Fin.snoc_last, h11]

/-- If two $(\mathcal{A}_m)$ triples $(\pi_1, \pi_2, \pi_3)$ and $(\sigma_1, \sigma_2, \sigma_3)$
and Boolean quadruples $(h_1, h_2, h_3, h_4)$ and $(g_1, g_2, g_3, g_4)$ satisfy the dual-bent
inverse-sum identity on $\mathbb{F}_2^m$, then the piecewise functions
$h'_i = \mathrm{piecewiseBoolFun}\,h_i\,g_i$ and piecewise permutations
$\phi_i = \mathrm{piecewisePerm}\,\pi_i\,\sigma_i$ satisfy the dual-bent inverse-sum identity on
$\mathbb{F}_2^{m+1}$. -/
theorem sum_piecewiseBoolFun_piecewisePerm_symm {m : ℕ}
    {π₁ π₂ π₃ σ₁ σ₂ σ₃ : Equiv.Perm (Fin m → ZMod 2)}
    (hπ : HasAmProperty π₁ π₂ π₃) (hσ : HasAmProperty σ₁ σ₂ σ₃)
    {h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄ : (Fin m → ZMod 2) → ZMod 2}
    (hh : ∀ y, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (hπ.pi4.symm y) = 1)
    (hg : ∀ y, g₁ (σ₁.symm y) + g₂ (σ₂.symm y) + g₃ (σ₃.symm y) + g₄ (hσ.pi4.symm y) = 1)
    (z : Fin (m + 1) → ZMod 2) :
    let hAm' := hasAmProperty_piecewisePerm hπ hσ
    piecewiseBoolFun h₁ g₁ ((piecewisePerm π₁ σ₁).symm z) +
      piecewiseBoolFun h₂ g₂ ((piecewisePerm π₂ σ₂).symm z) +
      piecewiseBoolFun h₃ g₃ ((piecewisePerm π₃ σ₃).symm z) +
      piecewiseBoolFun h₄ g₄ (hAm'.pi4.symm z) = 1 := by
  dsimp only
  set hAm' := hasAmProperty_piecewisePerm hπ hσ
  have hpi4 : hAm'.pi4 = piecewisePerm hπ.pi4 hσ.pi4 := by
    apply Equiv.ext
    intro w
    rw [hAm'.pi4_apply, ← Fin.snoc_init_self w]
    generalize w (Fin.last m) = t
    have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
    rcases ht with rfl | rfl
    · simp only [piecewisePerm_apply, piecewiseMap_snoc_zero, hσ.pi4_apply]
      exact (snoc_add_three_zero _ _ _).symm
    · simp only [piecewisePerm_apply, piecewiseMap_snoc_one, hπ.pi4_apply]
      exact (snoc_add_three_one _ _ _).symm
  rw [hpi4, ← Fin.snoc_init_self z]
  generalize z (Fin.last m) = t
  have ht : t = 0 ∨ t = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t
  rcases ht with rfl | rfl
  · simp only [piecewisePerm_symm, piecewisePerm_apply, piecewiseMap_snoc_zero,
      piecewiseBoolFun_snoc_zero]
    exact hg (Fin.init z)
  · simp only [piecewisePerm_symm, piecewisePerm_apply, piecewiseMap_snoc_one,
      piecewiseBoolFun_snoc_one]
    exact hh (Fin.init z)

/-- Recursive secondary construction of Maiorana–McFarland bent quadruples satisfying the dual bent
condition on $\mathbb{F}_2^{2m+2}$ and their bent 4-concatenation on $\mathbb{F}_2^{2m+4}$. -/
theorem isBentZMod2_piecewise_equalMMForm_and_concat4 {m : ℕ}
    {π₁ π₂ π₃ σ₁ σ₂ σ₃ : Equiv.Perm (Fin m → ZMod 2)}
    (hπ : HasAmProperty π₁ π₂ π₃) (hσ : HasAmProperty σ₁ σ₂ σ₃)
    {h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄ : (Fin m → ZMod 2) → ZMod 2}
    (hh : ∀ y, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (hπ.pi4.symm y) = 1)
    (hg : ∀ y, g₁ (σ₁.symm y) + g₂ (σ₂.symm y) + g₃ (σ₃.symm y) + g₄ (hσ.pi4.symm y) = 1) :
    let hAm' := hasAmProperty_piecewisePerm hπ hσ
    let f'₁ := equalMMForm (piecewisePerm π₁ σ₁) (piecewiseBoolFun h₁ g₁)
    let f'₂ := equalMMForm (piecewisePerm π₂ σ₂) (piecewiseBoolFun h₂ g₂)
    let f'₃ := equalMMForm (piecewisePerm π₃ σ₃) (piecewiseBoolFun h₃ g₃)
    let f'₄ := equalMMForm hAm'.pi4 (piecewiseBoolFun h₄ g₄)
    IsBentZMod2 f'₁ ∧ IsBentZMod2 f'₂ ∧ IsBentZMod2 f'₃ ∧ IsBentZMod2 f'₄ ∧
      (∀ z, bentDualZMod2 f'₁ z + bentDualZMod2 f'₂ z + bentDualZMod2 f'₃ z +
        bentDualZMod2 f'₄ z = 1) ∧
      IsBentZMod2 (n := 2 * (m + 2)) (concat4 f'₁ f'₂ f'₃ f'₄) := by
  dsimp only
  set hAm' := hasAmProperty_piecewisePerm hπ hσ
  let s' : (Fin (m + 1) → ZMod 2) → ZMod 2 :=
    piecewiseBoolFun h₁ g₁ + piecewiseBoolFun h₂ g₂ + piecewiseBoolFun h₃ g₃ +
      piecewiseBoolFun h₄ g₄
  have hs'_eq : piecewiseBoolFun h₁ g₁ + piecewiseBoolFun h₂ g₂ + piecewiseBoolFun h₃ g₃ + s' =
      piecewiseBoolFun h₄ g₄ := by
    ext w
    simp only [s', Pi.add_apply]
    have h' : ∀ a b c d : ZMod 2, a + b + c + (a + b + c + d) =
        (a + a) + (b + b) + (c + c) + d := fun _ _ _ _ ↦ by ring
    rw [h']
    simp [CharTwo.add_self_eq_zero]
  have hf'₄_eq :
      equalMMForm hAm'.pi4 (piecewiseBoolFun h₄ g₄) =
      fun z ↦
        equalMMForm (piecewisePerm π₁ σ₁) (piecewiseBoolFun h₁ g₁) z +
        equalMMForm (piecewisePerm π₂ σ₂) (piecewiseBoolFun h₂ g₂) z +
        equalMMForm (piecewisePerm π₃ σ₃) (piecewiseBoolFun h₃ g₃) z +
        s' ((equalBlockEquiv (m + 1)).symm z).2 := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv (m + 1)).surjective z
    simp only [equalMMForm_equalBlockEquiv, LinearEquiv.symm_apply_apply, hAm'.pi4_apply,
      dotProduct_add]
    have h1 := congrFun hs'_eq y
    simp only [Pi.add_apply] at h1
    rw [← h1]
    ring
  have hmain := isBentZMod2_concat4_equalMMForm_of_sum_eq_one hAm'
    (piecewiseBoolFun h₁ g₁) (piecewiseBoolFun h₂ g₂) (piecewiseBoolFun h₃ g₃) s'
    (fun u ↦ by
      rw [hs'_eq]
      exact sum_piecewiseBoolFun_piecewisePerm_symm hπ hσ hh hg u)
  dsimp only at hmain
  rw [← hf'₄_eq] at hmain
  exact ⟨(isBentZMod2_equalMMForm_iff _ _).mpr (piecewisePerm π₁ σ₁).bijective,
    (isBentZMod2_equalMMForm_iff _ _).mpr (piecewisePerm π₂ σ₂).bijective,
    (isBentZMod2_equalMMForm_iff _ _).mpr (piecewisePerm π₃ σ₃).bijective,
    hmain.1, hmain.2.1, hmain.2.2⟩

end RecursiveExtension

end Papers.arxiv_2310_10162
