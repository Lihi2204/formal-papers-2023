module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, Zeren Zheng, "Derivations and
   Hochschild cohomology of zigzag algebras", arXiv:2303.00349v1,
   https://arxiv.org/abs/2303.00349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2303_00349.BasisAndStructure

/-!
# Jordan Derivations and Anti-Derivations of Zigzag Algebras

This module formalizes the Section 3 remarks of Yanbo Li and Zeren Zheng, *"Derivations and
Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`), on `TauCeti.zigzagAlgebra K G`,
together with boundary and characteristic-$2$ counterexamples.

## Main declarations

- `jordanMul`, `IsJordanDerivation`, `isJordanDerivation_of_mem_derivationLieAlgebra`,
  `Derivation.isJordanDerivation`, `IsAntiDerivation`: the Jordan product $a \circ b = ab + ba$,
  Jordan derivations, derivation-to-Jordan implication, and anti-derivations.
- `eq_zero_of_isAntiDerivation`, `connected_bot_fin1`, `exists_nonzero_isAntiDerivation_fin1`:
  vanishing of all $K$-linear anti-derivations of $Z(G)$ when $G$ is connected and $|V| > 1$, plus
  the $1$-vertex counterexample over $\mathbb{Q}$.
- `mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two`,
  `isJordanDerivation_iff_mem_derivationLieAlgebra_of_isRightRegular_two`,
  `mem_derivationLieAlgebra_of_isJordanDerivation`,
  `isJordanDerivation_iff_mem_derivationLieAlgebra`,
  `exists_nonzero_isJordanDerivation_typeA2_rat`: every Jordan derivation of $Z(G)$ is a
  derivation whenever $2 \in K$ is right-regular (in particular over fields with
  $(2 : K) \neq 0$), together with an intended-domain witness on $Z(A_2)$ over $\mathbb{Q}$.
- `vertexCoord_mul`, `exists_isJordanDerivation_not_mem_derivationLieAlgebra_of_two_eq_zero`,
  `exists_isJordanDerivation_not_derivation_typeA2_zmod2`: characteristic-$2$ counterexamples.

## Source correspondence

Section 3, Remarks 3.2(2)(i)–(ii) of `main.tex` (`arXiv:2303.00349v1`),
proved under standard Lean axioms:
- Definitions (`main.tex:243-250`): `jordanMul`, `IsJordanDerivation`,
  `isJordanDerivation_of_mem_derivationLieAlgebra`, `Derivation.isJordanDerivation`,
  `IsAntiDerivation`.
- Remarks 3.2(2)(i) (`main.tex:257`): `eq_zero_of_isAntiDerivation`,
  `exists_nonzero_isAntiDerivation_fin1`.
- Remarks 3.2(2)(ii) (`main.tex:259`):
  `mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two`,
  `mem_derivationLieAlgebra_of_isJordanDerivation`,
  `isJordanDerivation_iff_mem_derivationLieAlgebra`.

## Formalization Notes

Remarks 3.2(2)(ii) (`main.tex:259` in `arXiv:2303.00349v1`) states over an arbitrary field $K$ that
every Jordan derivation of $Z(\Gamma)$ is a derivation. When $(2 : K) = 0$, this fails for every
nonempty finite simple graph $\Gamma$, including the connected $2$-vertex tree $A_2$ over
$\mathbb{F}_2$: for $i_0 \in V$, $\Theta(x) = \mathrm{vertexCoord}_{i_0}(x) \cdot c^{i_0}$ is a
Jordan derivation (by `vertexCoord_mul` and centrality of $c^{i_0}$) that is not a derivation
(`exists_isJordanDerivation_not_mem_derivationLieAlgebra_of_two_eq_zero`,
`exists_isJordanDerivation_not_derivation_typeA2_zmod2`). When $2 \in K$ is regular,
Remarks 3.2(2)(ii) holds for every finite simple graph
(`mem_derivationLieAlgebra_of_isJordanDerivation`).
-/

public section

namespace Papers.arxiv_2303_00349

open TauCeti

section Definitions

/-- The Jordan product $a \circ b = ab + ba$ on an associative ring $A$. -/
def jordanMul {A : Type*} [Ring A] (a b : A) : A := a * b + b * a

theorem jordanMul_def {A : Type*} [Ring A] :
    jordanMul (A := A) = fun a b ↦ a * b + b * a := by rfl

@[simp]
theorem jordanMul_apply {A : Type*} [Ring A] (a b : A) : jordanMul a b = a * b + b * a := by rfl

theorem jordanMul_comm {A : Type*} [Ring A] (a b : A) : jordanMul a b = jordanMul b a := by
  simp [add_comm]

theorem jordanMul_add {A : Type*} [Ring A] (a b c : A) :
    jordanMul a (b + c) = jordanMul a b + jordanMul a c := by
  simp only [jordanMul_apply, mul_add, add_mul]; abel

theorem add_jordanMul {A : Type*} [Ring A] (a b c : A) :
    jordanMul (a + b) c = jordanMul a c + jordanMul b c := by
  simp only [jordanMul_apply, mul_add, add_mul]; abel

theorem jordanMul_zero {A : Type*} [Ring A] (a : A) : jordanMul a 0 = 0 := by simp

theorem zero_jordanMul {A : Type*} [Ring A] (a : A) : jordanMul 0 a = 0 := by simp

theorem jordanMul_smul {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (r : K) (a b : A) : jordanMul a (r • b) = r • jordanMul a b := by simp [smul_add]

theorem smul_jordanMul {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (r : K) (a b : A) : jordanMul (r • a) b = r • jordanMul a b := by simp [smul_add]

/-- A $K$-linear map $\Theta : A \to_K A$ is a Jordan derivation if
$\Theta(a \circ b) = \Theta(a) \circ b + a \circ \Theta(b)$ for all $a, b \in A$. -/
def IsJordanDerivation (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Θ : A →ₗ[K] A) : Prop :=
  ∀ a b : A, Θ (jordanMul a b) = jordanMul (Θ a) b + jordanMul a (Θ b)

theorem isJordanDerivation_def (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] :
    IsJordanDerivation K (A := A) =
      fun Θ ↦ ∀ a b : A, Θ (jordanMul a b) = jordanMul (Θ a) b + jordanMul a (Θ b) := by rfl

@[simp]
theorem isJordanDerivation_iff (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Θ : A →ₗ[K] A) :
    IsJordanDerivation K Θ ↔
      ∀ a b : A, Θ (jordanMul a b) = jordanMul (Θ a) b + jordanMul a (Θ b) := by rfl

/-- Every derivation in `TauCeti.derivationLieAlgebra K A` is a Jordan derivation. -/
theorem isJordanDerivation_of_mem_derivationLieAlgebra {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {Θ : A →ₗ[K] A} (hΘ : Θ ∈ derivationLieAlgebra K A) :
    IsJordanDerivation K Θ := by
  rw [mem_derivationLieAlgebra] at hΘ
  intro a b; simp only [jordanMul_apply, map_add, hΘ]; abel

/-- Every `Derivation K A A` of a commutative $K$-algebra is a Jordan derivation. -/
theorem Derivation.isJordanDerivation {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : _root_.Derivation K A A) : IsJordanDerivation K D.toLinearMap := by
  refine isJordanDerivation_of_mem_derivationLieAlgebra (mem_derivationLieAlgebra.mpr fun x y ↦ ?_)
  change D (x * y) = D x * y + x * D y
  rw [D.leibniz x y, smul_eq_mul, smul_eq_mul, mul_comm y (D x), add_comm]

/-- A $K$-linear map $\Theta : A \to_K A$ is an anti-derivation if
$\Theta(ab) = \Theta(b)a + b\Theta(a)$ for all $a, b \in A$. -/
def IsAntiDerivation (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Θ : A →ₗ[K] A) : Prop :=
  ∀ a b : A, Θ (a * b) = Θ b * a + b * Θ a

theorem isAntiDerivation_def (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] :
    IsAntiDerivation K (A := A) = fun Θ ↦ ∀ a b : A, Θ (a * b) = Θ b * a + b * Θ a := by rfl

@[simp]
theorem isAntiDerivation_iff (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Θ : A →ₗ[K] A) :
    IsAntiDerivation K Θ ↔ ∀ a b : A, Θ (a * b) = Θ b * a + b * Θ a := by rfl

end Definitions

section GeneratorBilinearHelpers

variable {K : Type*} [CommRing K] {V : Type*} [Finite V] {G : SimpleGraph V}

private theorem eq_zero_of_eq_add_self {M : Type*} [AddCommGroup M] {x : M} (h : x = x + x) :
    x = 0 := by
  have h0 : x + x - x = x - x := congrArg (· - x) h.symm
  simpa [add_sub_cancel_right, sub_self] using h0

private theorem corner_mul_vertexIdem [DecidableEq V] (u v i : V) (z : zigzagAlgebra K G) :
    vertexIdem K G u * (vertexIdem K G i * z) * vertexIdem K G v +
      vertexIdem K G u * (z * vertexIdem K G i) * vertexIdem K G v =
      (if u = i then vertexIdem K G u * z * vertexIdem K G v else 0) +
        (if i = v then vertexIdem K G u * z * vertexIdem K G v else 0) := by
  congr 1
  · rw [← mul_assoc (vertexIdem K G u), vertexIdem_mul_vertexIdem]
    split_ifs <;> simp
  · rw [mul_assoc (vertexIdem K G u), mul_assoc z, vertexIdem_mul_vertexIdem]
    split_ifs with hiv
    · subst hiv; rw [← mul_assoc]
    · simp

/-- Peirce coordinate vanishing for any element $y \in Z(G)$ satisfying $y = y e^i + e^i y$. -/
private theorem coords_eq_zero_of_eq_mul_vertexIdem_add {i : V} {y : zigzagAlgebra K G}
    (hy : y = y * vertexIdem K G i + vertexIdem K G i * y) :
    (∀ r : V, vertexCoord K G r y = 0) ∧
      (∀ r : V, cycleCoord K G r y = 0) ∧
      (∀ {u v : V} (h : G.Adj u v), i ≠ u → i ≠ v → arrowCoord K G h y = 0) := by
  classical
  have hy' : y = vertexIdem K G i * y + y * vertexIdem K G i := by rw [add_comm]; exact hy
  have hdiag : ∀ r : V, vertexIdem K G r * y * vertexIdem K G r = 0 := fun r ↦ by
    have hc := congrArg (fun z ↦ vertexIdem K G r * z * vertexIdem K G r) hy'
    simp only [mul_add, add_mul, corner_mul_vertexIdem] at hc
    by_cases hri : r = i
    · subst hri; simp only [↓reduceIte] at hc; exact eq_zero_of_eq_add_self hc
    · simpa [hri, Ne.symm hri] using hc
  refine ⟨fun r ↦ by simpa [vertexIdem_mul_mul_self] using congrArg (vertexCoord K G r) (hdiag r),
    fun r ↦ by simpa [vertexIdem_mul_mul_self] using congrArg (cycleCoord K G r) (hdiag r),
    fun {u v} h hiu hiv ↦ ?_⟩
  have hc := congrArg (fun z ↦ vertexIdem K G u * z * vertexIdem K G v) hy'
  simp only [mul_add, add_mul, corner_mul_vertexIdem, Ne.symm hiu, hiv, ↓reduceIte, add_zero] at hc
  rw [vertexIdem_mul_mul_of_adj K G h] at hc
  simpa using congrArg (arrowCoord K G h) hc

private theorem mem_derivationLieAlgebra_of_generators
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G}
    (hVV : ∀ i j : V, Θ (vertexIdem K G i * vertexIdem K G j) =
      Θ (vertexIdem K G i) * vertexIdem K G j + vertexIdem K G i * Θ (vertexIdem K G j))
    (hVA : ∀ (k : V) {i j : V} (h : G.Adj i j), Θ (vertexIdem K G k * arrowGen K G h) =
      Θ (vertexIdem K G k) * arrowGen K G h + vertexIdem K G k * Θ (arrowGen K G h))
    (hVC : ∀ k i : V, Θ (vertexIdem K G k * cycleGen K G i) =
      Θ (vertexIdem K G k) * cycleGen K G i + vertexIdem K G k * Θ (cycleGen K G i))
    (hAV : ∀ {i j : V} (h : G.Adj i j) (k : V), Θ (arrowGen K G h * vertexIdem K G k) =
      Θ (arrowGen K G h) * vertexIdem K G k + arrowGen K G h * Θ (vertexIdem K G k))
    (hAA : ∀ {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l),
      Θ (arrowGen K G h₁ * arrowGen K G h₂) =
        Θ (arrowGen K G h₁) * arrowGen K G h₂ + arrowGen K G h₁ * Θ (arrowGen K G h₂))
    (hAC : ∀ {i j : V} (h : G.Adj i j) (k : V), Θ (arrowGen K G h * cycleGen K G k) =
      Θ (arrowGen K G h) * cycleGen K G k + arrowGen K G h * Θ (cycleGen K G k))
    (hCV : ∀ i k : V, Θ (cycleGen K G i * vertexIdem K G k) =
      Θ (cycleGen K G i) * vertexIdem K G k + cycleGen K G i * Θ (vertexIdem K G k))
    (hCA : ∀ (k : V) {i j : V} (h : G.Adj i j), Θ (cycleGen K G k * arrowGen K G h) =
      Θ (cycleGen K G k) * arrowGen K G h + cycleGen K G k * Θ (arrowGen K G h))
    (hCC : ∀ i j : V, Θ (cycleGen K G i * cycleGen K G j) =
      Θ (cycleGen K G i) * cycleGen K G j + cycleGen K G i * Θ (cycleGen K G j)) :
    Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) := by
  rw [mem_derivationLieAlgebra]
  have hL {x : zigzagAlgebra K G}
      (hV : ∀ j : V, Θ (x * vertexIdem K G j) = Θ x * vertexIdem K G j + x * Θ (vertexIdem K G j))
      (hA : ∀ {u v : V} (h : G.Adj u v),
        Θ (x * arrowGen K G h) = Θ x * arrowGen K G h + x * Θ (arrowGen K G h))
      (hC : ∀ j : V, Θ (x * cycleGen K G j) = Θ x * cycleGen K G j + x * Θ (cycleGen K G j))
      (y : zigzagAlgebra K G) : Θ (x * y) = Θ x * y + x * Θ y := by
    simpa using DFunLike.congr_fun
      (linearMap_ext_generators K G (f := Θ.comp (LinearMap.mulLeft K x))
        (g := LinearMap.mulLeft K (Θ x) + (LinearMap.mulLeft K x).comp Θ) hV hA hC) y
  have hRight (y : zigzagAlgebra K G) :
      Θ.comp (LinearMap.mulRight K y) =
        (LinearMap.mulRight K y).comp Θ + LinearMap.mulRight K (Θ y) :=
    linearMap_ext_generators K G (fun i ↦ by simpa using hL (hVV i) (fun h ↦ hVA i h) (hVC i) y)
      (fun h ↦ by simpa using hL (hAV h) (fun h₂ ↦ hAA h h₂) (hAC h) y)
      (fun i ↦ by simpa using hL (hCV i) (fun h ↦ hCA i h) (hCC i) y)
  exact fun a b ↦ by simpa using DFunLike.congr_fun (hRight b) a

end GeneratorBilinearHelpers

section AntiDerivations

private theorem isAntiDerivation_apply_vertexIdem_eq_zero {K : Type*} [CommRing K]
    {V : Type*} [Finite V] {G : SimpleGraph V} {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G}
    (hΘ : IsAntiDerivation K Θ) (i : V) : Θ (vertexIdem K G i) = 0 := by
  have heq : Θ (vertexIdem K G i) =
      Θ (vertexIdem K G i) * vertexIdem K G i + vertexIdem K G i * Θ (vertexIdem K G i) := by
    simpa [vertexIdem_mul_self] using hΘ (vertexIdem K G i) (vertexIdem K G i)
  obtain ⟨hV, hC, hA_noninc⟩ := coords_eq_zero_of_eq_mul_vertexIdem_add heq
  refine ext_coords K G (fun r ↦ by simp [hV r]) (fun {u v} h ↦ ?_) (fun r ↦ by simp [hC r])
  simp only [map_zero]
  by_cases hiu : i = u
  · subst hiu
    have hmul := hΘ (arrowGen K G h.symm) (vertexIdem K G i)
    rw [arrowGen_mul_vertexIdem_self, mul_arrowGen K G h.symm (Θ (vertexIdem K G i)), hV v,
      zero_smul, zero_add] at hmul
    have hleft := congrArg (vertexIdem K G i * ·) hmul
    simp only [mul_add, ← mul_assoc, vertexIdem_mul_self, mul_smul_comm,
      vertexIdem_mul_cycleGen_self] at hleft
    have hsub := congrArg (· - vertexIdem K G i * Θ (arrowGen K G h.symm)) hleft.symm
    rw [add_sub_cancel_right, sub_self] at hsub
    simpa using congrArg (cycleCoord K G i) hsub
  · by_cases hiv : i = v
    · subst hiv
      have hmul := hΘ (vertexIdem K G i) (arrowGen K G h.symm)
      rw [vertexIdem_mul_arrowGen_self, arrowGen_mul K G h.symm (Θ (vertexIdem K G i)), hV u,
        zero_smul, zero_add] at hmul
      have hright := congrArg (· * vertexIdem K G i) hmul
      simp only [add_mul, mul_assoc, vertexIdem_mul_self, smul_mul_assoc,
        cycleGen_mul_vertexIdem_self] at hright
      have hsub := congrArg (· - Θ (arrowGen K G h.symm) * vertexIdem K G i) hright.symm
      rw [sub_self, add_sub_cancel_left] at hsub
      simpa using congrArg (cycleCoord K G i) hsub
    · exact hA_noninc h hiu hiv

private theorem isAntiDerivation_apply_arrowGen_eq_zero {K : Type*} [CommRing K]
    {V : Type*} [Finite V] {G : SimpleGraph V} {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G}
    (hΘ : IsAntiDerivation K Θ) {i j : V} (h : G.Adj i j) : Θ (arrowGen K G h) = 0 := by
  have hR : Θ (arrowGen K G h) = Θ (arrowGen K G h) * vertexIdem K G i := by
    simpa [vertexIdem_mul_arrowGen_self, isAntiDerivation_apply_vertexIdem_eq_zero hΘ i] using
      hΘ (vertexIdem K G i) (arrowGen K G h)
  have hL : Θ (arrowGen K G h) = vertexIdem K G j * Θ (arrowGen K G h) := by
    simpa [arrowGen_mul_vertexIdem_self, isAntiDerivation_apply_vertexIdem_eq_zero hΘ j] using
      hΘ (arrowGen K G h) (vertexIdem K G j)
  have hform : Θ (arrowGen K G h) =
      arrowCoord K G h.symm (Θ (arrowGen K G h)) • arrowGen K G h.symm := by
    rw [← vertexIdem_mul_mul_of_adj K G h.symm (Θ (arrowGen K G h)), ← hL, ← hR]
  have hsq := hΘ (arrowGen K G h) (arrowGen K G h)
  rw [arrowGen_mul_self, map_zero, hform, smul_mul_assoc, mul_smul_comm,
    arrowGen_mul_arrowGen_symm, arrowGen_mul_arrowGen_symm] at hsq
  have hcoord := congrArg (cycleCoord K G i) hsq.symm
  simp only [map_add, map_smul, cycleCoord_cycleGen_of_ne K G h.ne, cycleCoord_cycleGen_self,
    smul_eq_mul, mul_zero, zero_add, mul_one, map_zero] at hcoord
  rw [hform, hcoord, zero_smul]

/-- For a connected finite simple graph $G$ on a nontrivial vertex set $V$, every $K$-linear
anti-derivation of $Z(G)$ vanishes. -/
theorem eq_zero_of_isAntiDerivation {K : Type*} [CommRing K] {V : Type*} [Finite V]
    {G : SimpleGraph V} [Nontrivial V] (hconn : G.Connected)
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsAntiDerivation K Θ) : Θ = 0 := by
  refine linearMap_ext_generators K G
    (fun i ↦ by simpa using isAntiDerivation_apply_vertexIdem_eq_zero hΘ i)
    (fun h ↦ by simpa using isAntiDerivation_apply_arrowGen_eq_zero hΘ h) (fun i ↦ ?_)
  obtain ⟨w, hwi⟩ := exists_ne i
  obtain ⟨p⟩ := hconn i w
  obtain ⟨j, h⟩ : ∃ j : V, G.Adj i j := by
    cases p with | nil => exact False.elim (hwi rfl) | cons h _ => exact ⟨_, h⟩
  rw [← arrowGen_mul_arrowGen_symm K G h, hΘ]
  simp [isAntiDerivation_apply_arrowGen_eq_zero hΘ h,
    isAntiDerivation_apply_arrowGen_eq_zero hΘ h.symm]

/-- The $1$-vertex empty graph $(\mathrm{Fin}\ 1, \bot)$ is connected. -/
theorem connected_bot_fin1 : (⊥ : SimpleGraph (Fin 1)).Connected where
  preconnected u v := by rw [Subsingleton.elim u v]
  nonempty := ⟨0⟩

/-- On the connected $1$-vertex graph $(\mathrm{Fin}\ 1, \bot)$ over $\mathbb{Q}$, there exists a
nonzero $\mathbb{Q}$-linear anti-derivation of $Z(\bot)$ (sending $e^0 \mapsto 0$ and
$c^0 \mapsto c^0$), showing `[Nontrivial V]` cannot be dropped from
`eq_zero_of_isAntiDerivation`. -/
theorem exists_nonzero_isAntiDerivation_fin1 :
    ∃ Θ : zigzagAlgebra ℚ (⊥ : SimpleGraph (Fin 1)) →ₗ[ℚ]
        zigzagAlgebra ℚ (⊥ : SimpleGraph (Fin 1)),
      IsAntiDerivation ℚ Θ ∧ Θ ≠ 0 := by
  let G : SimpleGraph (Fin 1) := ⊥
  let Θ : zigzagAlgebra ℚ G →ₗ[ℚ] zigzagAlgebra ℚ G :=
    mkLinearMap ℚ G (fun _ ↦ 0) (fun _ _ h ↦ False.elim h) (fun i ↦ cycleGen ℚ G i)
  have hx (x : zigzagAlgebra ℚ G) :
      x = vertexCoord ℚ G 0 x • vertexIdem ℚ G 0 + cycleCoord ℚ G 0 x • cycleGen ℚ G 0 :=
    ext_coords ℚ G (fun i ↦ by rw [Subsingleton.elim i 0]; simp)
      (fun h ↦ False.elim h) (fun i ↦ by rw [Subsingleton.elim i 0]; simp)
  have hΘ_eq (x : zigzagAlgebra ℚ G) : Θ x = cycleCoord ℚ G 0 x • cycleGen ℚ G 0 := by
    conv_lhs => rw [hx x]; simp [Θ]
  refine ⟨Θ, fun a b ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hΘ_eq a, hΘ_eq b, smul_mul_assoc, cycleGen_mul, mul_smul_comm, mul_cycleGen,
      smul_smul, smul_smul, ← add_smul]
    conv_lhs => rw [hx a, hx b]
    simp only [Θ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, vertexIdem_mul_self,
      vertexIdem_mul_cycleGen_self, cycleGen_mul_vertexIdem_self, cycleGen_mul_cycleGen, smul_zero,
      add_zero, map_add, map_smul, mkLinearMap_vertexIdem, mkLinearMap_cycleGen, zero_add,
      ← add_smul]
    congr 1; ring
  · have hc : cycleCoord ℚ G 0 (Θ (cycleGen ℚ G 0)) = 0 := by simp [h0]
    simp [Θ] at hc

end AntiDerivations

section JordanDerivations

section RightRegularTwo

variable {K : Type*} [CommRing K] {V : Type*} [Finite V] {G : SimpleGraph V}

private theorem eq_zero_of_add_self_eq_zero_scalar (h2 : IsRightRegular (2 : K)) {r : K}
    (hr : r + r = 0) : r = 0 :=
  h2 (show r * 2 = 0 * 2 by rw [mul_comm, two_mul, hr, zero_mul])

private theorem eq_zero_of_add_self_eq_zero_zigzag (h2 : IsRightRegular (2 : K))
    {x : zigzagAlgebra K G} (hx : x + x = 0) : x = 0 :=
  ext_coords K G
    (fun i ↦ by
      simpa using eq_zero_of_add_self_eq_zero_scalar h2
        (by simpa [map_add] using congrArg (vertexCoord K G i) hx))
    (fun h ↦ by
      simpa using eq_zero_of_add_self_eq_zero_scalar h2
        (by simpa [map_add] using congrArg (arrowCoord K G h) hx))
    (fun i ↦ by
      simpa using eq_zero_of_add_self_eq_zero_scalar h2
        (by simpa [map_add] using congrArg (cycleCoord K G i) hx))

private theorem eq_of_add_self_eq_zigzag (h2 : IsRightRegular (2 : K))
    {x y : zigzagAlgebra K G} (hxy : x + x = y + y) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_add_self_eq_zero_zigzag h2 <| by
    rw [show (x - y) + (x - y) = (x + x) - (y + y) by abel, sub_eq_zero.mpr hxy]

private theorem isJordanDerivation_vertexIdem_peirce (h2 : IsRightRegular (2 : K))
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ) (i : V) :
    Θ (vertexIdem K G i) =
      Θ (vertexIdem K G i) * vertexIdem K G i + vertexIdem K G i * Θ (vertexIdem K G i) := by
  apply eq_of_add_self_eq_zigzag h2
  have h := hΘ (vertexIdem K G i) (vertexIdem K G i)
  simp only [jordanMul_apply, vertexIdem_mul_self, map_add] at h
  rw [h]; abel

private theorem isJordanDerivation_arrowCoord_vertexIdem_add
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ)
    {i j : V} (h : G.Adj i j) :
    arrowCoord K G h (Θ (vertexIdem K G i)) + arrowCoord K G h (Θ (vertexIdem K G j)) = 0 := by
  classical
  have hij := hΘ (vertexIdem K G i) (vertexIdem K G j)
  simp only [jordanMul_apply, vertexIdem_mul_of_ne K G h.ne, vertexIdem_mul_of_ne K G h.ne.symm,
    add_zero, map_zero] at hij
  have hc := congrArg (fun z ↦ vertexIdem K G i * z * vertexIdem K G j) hij.symm
  rw [add_comm (Θ (vertexIdem K G i) * vertexIdem K G j)] at hc
  simp only [mul_add, add_mul, mul_zero, zero_mul, corner_mul_vertexIdem, h.ne, ↓reduceIte,
    zero_add, add_zero] at hc
  rw [vertexIdem_mul_mul_of_adj K G h, vertexIdem_mul_mul_of_adj K G h] at hc
  simpa [map_add] using congrArg (arrowCoord K G h) hc

private theorem isJordanDerivation_apply_arrowGen (h2 : IsRightRegular (2 : K))
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ)
    {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) =
      arrowCoord K G h (Θ (arrowGen K G h)) • arrowGen K G h +
        arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G i +
        arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G j := by
  classical
  obtain ⟨hVi, _, _⟩ :=
    coords_eq_zero_of_eq_mul_vertexIdem_add (isJordanDerivation_vertexIdem_peirce h2 hΘ i)
  obtain ⟨hVj, _, _⟩ :=
    coords_eq_zero_of_eq_mul_vertexIdem_add (isJordanDerivation_vertexIdem_peirce h2 hΘ j)
  have hanti := isJordanDerivation_arrowCoord_vertexIdem_add hΘ h.symm
  have heqL : Θ (arrowGen K G h) =
      arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G j +
        arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G i +
        (vertexIdem K G i * Θ (arrowGen K G h) + Θ (arrowGen K G h) * vertexIdem K G i) := by
    have hL := hΘ (vertexIdem K G i) (arrowGen K G h)
    simp only [jordanMul_apply, vertexIdem_mul_arrowGen_self,
      arrowGen_mul_vertexIdem_of_ne K G h h.ne, add_zero] at hL
    rwa [mul_arrowGen K G h (Θ (vertexIdem K G i)), arrowGen_mul K G h (Θ (vertexIdem K G i)),
      hVi i, hVi j, zero_smul, zero_add, zero_add] at hL
  have heqR : Θ (arrowGen K G h) =
      (vertexIdem K G j * Θ (arrowGen K G h) + Θ (arrowGen K G h) * vertexIdem K G j) +
        (arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G i +
          arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G j) := by
    have hR := hΘ (arrowGen K G h) (vertexIdem K G j)
    simp only [jordanMul_apply, arrowGen_mul_vertexIdem_self,
      vertexIdem_mul_arrowGen_of_ne K G h h.ne.symm, add_zero] at hR
    rw [arrowGen_mul K G h (Θ (vertexIdem K G j)), mul_arrowGen K G h (Θ (vertexIdem K G j)),
      hVj j, hVj i, zero_smul, zero_add, zero_add,
      add_comm (Θ (arrowGen K G h) * vertexIdem K G j)] at hR
    exact hR
  have hcycle_corner : ∀ (u v k : V), u ≠ v →
      vertexIdem K G u * cycleGen K G k * vertexIdem K G v = 0 := fun u v k huv ↦ by
    rw [vertexIdem_mul_cycleGen]
    split_ifs with huk
    · subst huk; exact cycleGen_mul_vertexIdem_of_ne K G huv
    · exact zero_mul _
  have hdiag_i : vertexIdem K G i * Θ (arrowGen K G h) * vertexIdem K G i =
      arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G i := by
    have hc := congrArg (fun z ↦ vertexIdem K G i * z * vertexIdem K G i) heqL
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      vertexIdem_mul_cycleGen_of_ne K G h.ne, smul_zero, zero_add,
      vertexIdem_mul_cycleGen_self, cycleGen_mul_vertexIdem_self, corner_mul_vertexIdem,
      ↓reduceIte] at hc
    have hsum : arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G i +
        vertexIdem K G i * Θ (arrowGen K G h) * vertexIdem K G i = 0 := by
      have hsub := congrArg (· - vertexIdem K G i * Θ (arrowGen K G h) * vertexIdem K G i) hc.symm
      rwa [sub_self, ← add_assoc, add_sub_cancel_right] at hsub
    rw [eq_neg_of_add_eq_zero_left hanti, neg_smul]
    exact eq_neg_of_add_eq_zero_right hsum
  have hdiag_j : vertexIdem K G j * Θ (arrowGen K G h) * vertexIdem K G j =
      arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G j := by
    simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, vertexIdem_mul_cycleGen_self,
      cycleGen_mul_vertexIdem_self, vertexIdem_mul_cycleGen_of_ne K G h.ne.symm,
      corner_mul_vertexIdem, h.ne, h.ne.symm] using
      congrArg (fun z ↦ vertexIdem K G j * z * vertexIdem K G j) heqL
  have hdiag_other (r : V) (hri : r ≠ i) (hrj : r ≠ j) :
      vertexIdem K G r * Θ (arrowGen K G h) * vertexIdem K G r = 0 := by
    simpa [mul_add, add_mul, mul_smul_comm, vertexIdem_mul_cycleGen_of_ne K G hrj,
      vertexIdem_mul_cycleGen_of_ne K G hri, corner_mul_vertexIdem, hri, Ne.symm hri] using
      congrArg (fun z ↦ vertexIdem K G r * z * vertexIdem K G r) heqL
  have hV_all (r : V) : vertexCoord K G r (Θ (arrowGen K G h)) = 0 := by
    by_cases hri : r = i
    · subst hri; simpa [vertexIdem_mul_mul_self] using congrArg (vertexCoord K G r) hdiag_i
    · by_cases hrj : r = j
      · subst hrj; simpa [vertexIdem_mul_mul_self] using congrArg (vertexCoord K G r) hdiag_j
      · simpa [vertexIdem_mul_mul_self] using
          congrArg (vertexCoord K G r) (hdiag_other r hri hrj)
  have hu_symm : arrowCoord K G h.symm (Θ (arrowGen K G h)) = 0 := by
    have hsq := hΘ (arrowGen K G h) (arrowGen K G h)
    simp only [jordanMul_apply, arrowGen_mul_self, add_zero, map_zero] at hsq
    rw [mul_arrowGen K G h (Θ (arrowGen K G h)), arrowGen_mul K G h (Θ (arrowGen K G h)),
      hV_all i, hV_all j, zero_smul, zero_add] at hsq
    have hc := congrArg (cycleCoord K G i) hsq.symm
    simp only [map_add, map_smul, cycleCoord_cycleGen_of_ne K G h.ne, cycleCoord_cycleGen_self,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, map_zero] at hc
    exact eq_zero_of_add_self_eq_zero_scalar h2 hc
  refine ext_coords K G (fun r ↦ by simp [hV_all r]) (fun {u v} h' ↦ ?_) (fun r ↦ ?_)
  · simp only [map_add, map_smul, arrowCoord_cycleGen, smul_eq_mul, mul_zero, add_zero]
    by_cases hij_eq : i = u ∧ j = v
    · rcases hij_eq with ⟨rfl, rfl⟩
      obtain rfl : h = h' := Subsingleton.elim _ _; simp
    · rw [not_and_or] at hij_eq
      rw [arrowCoord_arrowGen_of_ne K G h' h (hij_eq.imp Ne.symm Ne.symm), mul_zero]
      by_cases hji_eq : j = u ∧ i = v
      · rcases hji_eq with ⟨rfl, rfl⟩
        obtain rfl : h' = h.symm := Subsingleton.elim _ _; exact hu_symm
      · by_cases hiu_iv : i ≠ u ∧ i ≠ v
        · rcases hiu_iv with ⟨hiu, hiv⟩
          have hc := congrArg (fun z ↦ vertexIdem K G u * z * vertexIdem K G v) heqL
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
            hcycle_corner u v j h'.ne, hcycle_corner u v i h'.ne, smul_zero, zero_add,
            corner_mul_vertexIdem, Ne.symm hiu, hiv, ↓reduceIte] at hc
          rw [vertexIdem_mul_mul_of_adj K G h'] at hc
          simpa using congrArg (arrowCoord K G h') hc
        · have hju_jv : j ≠ u ∧ j ≠ v := by
            rw [not_and_or, not_not, not_not] at hiu_iv
            rw [not_and_or] at hji_eq
            rcases hiu_iv with rfl | rfl
            · exact ⟨h.ne.symm, hij_eq.resolve_left (not_not.mpr rfl)⟩
            · exact ⟨hji_eq.resolve_right (not_not.mpr rfl), h.ne.symm⟩
          rcases hju_jv with ⟨hju, hjv⟩
          have hc := congrArg (fun z ↦ vertexIdem K G u * z * vertexIdem K G v) heqR
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
            hcycle_corner u v i h'.ne, hcycle_corner u v j h'.ne, smul_zero, add_zero,
            corner_mul_vertexIdem, Ne.symm hju, hjv, ↓reduceIte] at hc
          rw [vertexIdem_mul_mul_of_adj K G h'] at hc
          simpa using congrArg (arrowCoord K G h') hc
  · by_cases hri : r = i
    · subst hri; simpa [vertexIdem_mul_mul_self, cycleCoord_cycleGen_of_ne K G h.ne] using
        congrArg (cycleCoord K G r) hdiag_i
    · by_cases hrj : r = j
      · subst hrj; simpa [vertexIdem_mul_mul_self, cycleCoord_cycleGen_of_ne K G h.ne.symm] using
          congrArg (cycleCoord K G r) hdiag_j
      · simpa [vertexIdem_mul_mul_self, cycleCoord_cycleGen_of_ne K G hri,
          cycleCoord_cycleGen_of_ne K G hrj] using
          congrArg (cycleCoord K G r) (hdiag_other r hri hrj)

private theorem isJordanDerivation_apply_cycleGen (h2 : IsRightRegular (2 : K))
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ) (i : V) :
    Θ (cycleGen K G i) = cycleCoord K G i (Θ (cycleGen K G i)) • cycleGen K G i := by
  classical
  obtain ⟨hVi, _, _⟩ :=
    coords_eq_zero_of_eq_mul_vertexIdem_add (isJordanDerivation_vertexIdem_peirce h2 hΘ i)
  have hec : Θ (cycleGen K G i) + Θ (cycleGen K G i) =
      vertexIdem K G i * Θ (cycleGen K G i) + Θ (cycleGen K G i) * vertexIdem K G i := by
    have h := hΘ (vertexIdem K G i) (cycleGen K G i)
    simp only [jordanMul_apply, vertexIdem_mul_cycleGen_self, cycleGen_mul_vertexIdem_self,
      map_add] at h
    rwa [mul_cycleGen K G i (Θ (vertexIdem K G i)), cycleGen_mul K G i (Θ (vertexIdem K G i)),
      hVi i, zero_smul, add_zero, zero_add] at h
  have hVi_c : vertexCoord K G i (Θ (cycleGen K G i)) = 0 := by
    have hcc := hΘ (cycleGen K G i) (cycleGen K G i)
    simp only [jordanMul_apply, cycleGen_mul_cycleGen, add_zero, map_zero] at hcc
    rw [mul_cycleGen K G i (Θ (cycleGen K G i)), cycleGen_mul K G i (Θ (cycleGen K G i))] at hcc
    have hc := congrArg (cycleCoord K G i) hcc.symm
    simp only [map_add, map_smul, cycleCoord_cycleGen_self, smul_eq_mul, mul_one, map_zero] at hc
    exact eq_zero_of_add_self_eq_zero_scalar h2 (eq_zero_of_add_self_eq_zero_scalar h2 hc)
  have hdiag_ne (r : V) (hri : r ≠ i) :
      vertexIdem K G r * Θ (cycleGen K G i) * vertexIdem K G r = 0 :=
    eq_zero_of_add_self_eq_zero_zigzag h2 <| by
      simpa [mul_add, add_mul, corner_mul_vertexIdem, hri, Ne.symm hri] using
        congrArg (fun z ↦ vertexIdem K G r * z * vertexIdem K G r) hec
  refine ext_coords K G (fun r ↦ ?_) (fun {u v} h ↦ ?_) (fun r ↦ ?_)
  · simp only [map_smul, vertexCoord_cycleGen, smul_eq_mul, mul_zero]
    by_cases hri : r = i
    · exact hri ▸ hVi_c
    · simpa [vertexIdem_mul_mul_self] using congrArg (vertexCoord K G r) (hdiag_ne r hri)
  · simp only [map_smul, arrowCoord_cycleGen, smul_eq_mul, mul_zero]
    have hc := congrArg (fun z ↦ vertexIdem K G u * z * vertexIdem K G v) hec
    simp only [mul_add, add_mul, corner_mul_vertexIdem] at hc
    have h0 : vertexIdem K G u * Θ (cycleGen K G i) * vertexIdem K G v = 0 := by
      by_cases hiu : u = i
      · subst hiu; simp only [↓reduceIte, h.ne, add_zero] at hc
        exact eq_zero_of_eq_add_self hc.symm
      · by_cases hiv : i = v
        · subst hiv; simp only [hiu, ↓reduceIte, zero_add] at hc
          exact eq_zero_of_eq_add_self hc.symm
        · simp only [hiu, hiv, ↓reduceIte, add_zero] at hc
          exact eq_zero_of_add_self_eq_zero_zigzag h2 hc
    rw [vertexIdem_mul_mul_of_adj K G h] at h0
    simpa using congrArg (arrowCoord K G h) h0
  · by_cases hri : r = i
    · subst hri; simp
    · simpa [vertexIdem_mul_mul_self, cycleCoord_cycleGen_of_ne K G hri] using
        congrArg (cycleCoord K G r) (hdiag_ne r hri)

private theorem isJordanDerivation_cycleCoord_eq_add_arrowCoord (h2 : IsRightRegular (2 : K))
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ)
    {i j : V} (h : G.Adj i j) :
    cycleCoord K G i (Θ (cycleGen K G i)) =
      arrowCoord K G h (Θ (arrowGen K G h)) +
        arrowCoord K G h.symm (Θ (arrowGen K G h.symm)) := by
  have heq := hΘ (arrowGen K G h) (arrowGen K G h.symm)
  rw [jordanMul_apply, arrowGen_mul_arrowGen_symm, arrowGen_mul_arrowGen_symm, map_add,
    isJordanDerivation_apply_cycleGen h2 hΘ i, isJordanDerivation_apply_cycleGen h2 hΘ j,
    isJordanDerivation_apply_arrowGen h2 hΘ h,
    isJordanDerivation_apply_arrowGen h2 hΘ h.symm] at heq
  simp only [jordanMul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    cycleGen_mul_arrowGen, arrowGen_mul_cycleGen, smul_zero, add_zero,
    arrowGen_mul_arrowGen_symm] at heq
  simpa [cycleCoord_cycleGen_of_ne K G h.ne] using congrArg (cycleCoord K G i) heq

/-- Over any commutative ring $K$ in which $2$ is right-regular and any finite simple graph $G$,
every $K$-linear Jordan derivation of $Z(G)$ is a derivation. -/
theorem mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two
    (h2 : IsRightRegular (2 : K)) {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G}
    (hΘ : IsJordanDerivation K Θ) :
    Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) := by
  classical
  have hpeirce := isJordanDerivation_vertexIdem_peirce h2 hΘ
  have hV_zero (k r : V) : vertexCoord K G r (Θ (vertexIdem K G k)) = 0 :=
    (coords_eq_zero_of_eq_mul_vertexIdem_add (hpeirce k)).1 r
  have hA_noninc (k : V) {u v : V} (h : G.Adj u v) (hku : k ≠ u) (hkv : k ≠ v) :
      arrowCoord K G h (Θ (vertexIdem K G k)) = 0 :=
    (coords_eq_zero_of_eq_mul_vertexIdem_add (hpeirce k)).2.2 h hku hkv
  refine mem_derivationLieAlgebra_of_generators
    (fun i j ↦ ?_) (fun k {i j} h ↦ ?_) (fun k i ↦ ?_)
    (fun {i j} h k ↦ ?_) (fun {i₁ j₁ k₁ l₁} h₁ h₂ ↦ ?_) (fun {i j} h k ↦ ?_)
    (fun i k ↦ ?_) (fun k {i j} h ↦ ?_) (fun i j ↦ ?_)
  · by_cases hij : i = j
    · subst hij; simpa [vertexIdem_mul_self] using hpeirce i
    · rw [vertexIdem_mul_of_ne K G hij, map_zero]
      have h1 : Θ (vertexIdem K G i) * vertexIdem K G j =
          vertexIdem K G i * Θ (vertexIdem K G i) * vertexIdem K G j := by
        conv_lhs => rw [hpeirce i]
        rw [add_mul, mul_assoc (Θ _), vertexIdem_mul_of_ne K G hij, mul_zero, zero_add]
      have h2' : vertexIdem K G i * Θ (vertexIdem K G j) =
          vertexIdem K G i * Θ (vertexIdem K G j) * vertexIdem K G j := by
        conv_lhs => rw [hpeirce j]
        rw [mul_add, ← mul_assoc _ (vertexIdem K G j), vertexIdem_mul_of_ne K G hij, zero_mul,
          add_zero, mul_assoc]
      rw [h1, h2']
      by_cases hadj : G.Adj i j
      · rw [vertexIdem_mul_mul_of_adj K G hadj, vertexIdem_mul_mul_of_adj K G hadj, ← add_smul,
          isJordanDerivation_arrowCoord_vertexIdem_add hΘ hadj, zero_smul]
      · rw [vertexIdem_mul_mul_eq_zero_of_ne_of_not_adj K G hij hadj,
          vertexIdem_mul_mul_eq_zero_of_ne_of_not_adj K G hij hadj, add_zero]
  · rw [mul_arrowGen K G h (Θ (vertexIdem K G k)), hV_zero k i, zero_smul, zero_add]
    by_cases hki : k = i
    · subst hki; rw [vertexIdem_mul_arrowGen_self, isJordanDerivation_apply_arrowGen h2 hΘ h]
      simp only [mul_add, mul_smul_comm, vertexIdem_mul_arrowGen_self,
        vertexIdem_mul_cycleGen_self, vertexIdem_mul_cycleGen_of_ne K G h.ne, smul_zero, add_zero]
      abel
    · rw [vertexIdem_mul_arrowGen_of_ne K G h hki, map_zero,
        isJordanDerivation_apply_arrowGen h2 hΘ h]
      by_cases hkj : k = j
      · subst hkj
        simp only [mul_add, mul_smul_comm, vertexIdem_mul_arrowGen_of_ne K G h h.ne.symm,
          vertexIdem_mul_cycleGen_of_ne K G h.ne.symm, vertexIdem_mul_cycleGen_self, smul_zero,
          zero_add]
        rw [← add_smul, isJordanDerivation_arrowCoord_vertexIdem_add hΘ h.symm, zero_smul]
      · simp only [mul_add, mul_smul_comm, vertexIdem_mul_arrowGen_of_ne K G h hki,
          vertexIdem_mul_cycleGen_of_ne K G hki, vertexIdem_mul_cycleGen_of_ne K G hkj, smul_zero,
          add_zero]; rw [hA_noninc k h.symm hkj hki, zero_smul]
  · rw [mul_cycleGen K G i (Θ (vertexIdem K G k)), hV_zero k i, zero_smul, zero_add,
      isJordanDerivation_apply_cycleGen h2 hΘ i]
    by_cases hki : k = i
    · subst hki; rw [vertexIdem_mul_cycleGen_self, mul_smul_comm, vertexIdem_mul_cycleGen_self]
      exact isJordanDerivation_apply_cycleGen h2 hΘ k
    · simp [vertexIdem_mul_cycleGen_of_ne K G hki]
  · rw [arrowGen_mul K G h (Θ (vertexIdem K G k)), hV_zero k j, zero_smul, zero_add]
    by_cases hkj : k = j
    · subst hkj; rw [arrowGen_mul_vertexIdem_self, isJordanDerivation_apply_arrowGen h2 hΘ h]
      simp only [add_mul, smul_mul_assoc, arrowGen_mul_vertexIdem_self,
        cycleGen_mul_vertexIdem_of_ne K G h.ne, cycleGen_mul_vertexIdem_self, smul_zero, add_zero]
      abel
    · rw [arrowGen_mul_vertexIdem_of_ne K G h hkj, map_zero,
        isJordanDerivation_apply_arrowGen h2 hΘ h]
      by_cases hki : k = i
      · subst hki; simp only [add_mul, smul_mul_assoc, arrowGen_mul_vertexIdem_of_ne K G h h.ne,
          cycleGen_mul_vertexIdem_self, cycleGen_mul_vertexIdem_of_ne K G h.ne.symm, smul_zero,
          zero_add, add_zero]
        rw [← add_smul, isJordanDerivation_arrowCoord_vertexIdem_add hΘ h.symm, zero_smul]
      · simp only [add_mul, smul_mul_assoc, arrowGen_mul_vertexIdem_of_ne K G h hkj,
          cycleGen_mul_vertexIdem_of_ne K G (Ne.symm hki),
          cycleGen_mul_vertexIdem_of_ne K G (Ne.symm hkj), smul_zero, add_zero]
        rw [hA_noninc k h.symm hkj hki, zero_smul, add_zero]
  · have hL : Θ (arrowGen K G h₁) * arrowGen K G h₂ =
        arrowCoord K G h₁ (Θ (arrowGen K G h₁)) • (arrowGen K G h₁ * arrowGen K G h₂) := by
      rw [isJordanDerivation_apply_arrowGen h2 hΘ h₁]; simp [add_mul]
    have hR : arrowGen K G h₁ * Θ (arrowGen K G h₂) =
        arrowCoord K G h₂ (Θ (arrowGen K G h₂)) • (arrowGen K G h₁ * arrowGen K G h₂) := by
      rw [isJordanDerivation_apply_arrowGen h2 hΘ h₂]; simp [mul_add]
    rw [hL, hR, ← add_smul]
    by_cases hcond : k₁ = j₁ ∧ l₁ = i₁
    · rcases hcond with ⟨rfl, rfl⟩; obtain rfl : h₂ = h₁.symm := Subsingleton.elim _ _
      rw [arrowGen_mul_arrowGen_symm, isJordanDerivation_apply_cycleGen h2 hΘ _,
        isJordanDerivation_cycleCoord_eq_add_arrowCoord h2 hΘ h₁]
    · rw [not_and_or] at hcond
      rw [arrowGen_mul_arrowGen_of_ne K G h₁ h₂ hcond, map_zero, smul_zero]
  · rw [arrowGen_mul_cycleGen, map_zero, isJordanDerivation_apply_arrowGen h2 hΘ h,
      isJordanDerivation_apply_cycleGen h2 hΘ k]; simp [add_mul]
  · rw [cycleGen_mul K G i (Θ (vertexIdem K G k)), hV_zero k i, zero_smul, add_zero,
      isJordanDerivation_apply_cycleGen h2 hΘ i]
    by_cases hik : i = k
    · subst hik; rw [cycleGen_mul_vertexIdem_self, smul_mul_assoc, cycleGen_mul_vertexIdem_self]
      exact isJordanDerivation_apply_cycleGen h2 hΘ i
    · simp [cycleGen_mul_vertexIdem_of_ne K G hik]
  · rw [cycleGen_mul_arrowGen, map_zero, isJordanDerivation_apply_cycleGen h2 hΘ k,
      isJordanDerivation_apply_arrowGen h2 hΘ h]; simp [mul_add]
  · rw [cycleGen_mul_cycleGen, map_zero, isJordanDerivation_apply_cycleGen h2 hΘ i,
      isJordanDerivation_apply_cycleGen h2 hΘ j]; simp

/-- Equivalence between Jordan derivations and derivations of $Z(G)$ when $2 \in K$ is
right-regular. -/
theorem isJordanDerivation_iff_mem_derivationLieAlgebra_of_isRightRegular_two
    (h2 : IsRightRegular (2 : K)) (Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G) :
    IsJordanDerivation K Θ ↔ Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) :=
  ⟨mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two h2,
    isJordanDerivation_of_mem_derivationLieAlgebra⟩

end RightRegularTwo

section FieldNotCharTwo

/-- Over a field $K$ with $(2 : K) \neq 0$, every $K$-linear Jordan derivation of $Z(G)$ is a
derivation. -/
theorem mem_derivationLieAlgebra_of_isJordanDerivation {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G} (hΘ : IsJordanDerivation K Θ) :
    Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) :=
  mem_derivationLieAlgebra_of_isJordanDerivation_of_isRightRegular_two
    (fun _ _ hxy ↦ mul_right_cancel₀ h2 hxy) hΘ

/-- Over a field $K$ with $(2 : K) \neq 0$, a $K$-linear map on $Z(G)$ is a Jordan derivation if
and only if it is a derivation. -/
theorem isJordanDerivation_iff_mem_derivationLieAlgebra {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G) :
    IsJordanDerivation K Θ ↔ Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) :=
  ⟨mem_derivationLieAlgebra_of_isJordanDerivation h2,
    isJordanDerivation_of_mem_derivationLieAlgebra⟩

/-- Intended-domain non-vacuity witness on `TypeAZigzagAlgebra ℚ 2` (`SimpleGraph.pathGraph 2`):
`SimpleGraph.pathGraph 2` is a tree, `(2 : ℚ) ≠ 0`, and the inner derivation $[e^0, -]$ is a
nonzero Jordan derivation and derivation of $Z(A_2)$ over $\mathbb{Q}$. -/
theorem exists_nonzero_isJordanDerivation_typeA2_rat :
    (SimpleGraph.pathGraph 2).IsTree ∧ (2 : ℚ) ≠ 0 ∧
      ∃ Θ : TypeAZigzagAlgebra ℚ 2 →ₗ[ℚ] TypeAZigzagAlgebra ℚ 2,
        Θ ≠ 0 ∧ IsJordanDerivation ℚ Θ ∧
          Θ ∈ derivationLieAlgebra ℚ (TypeAZigzagAlgebra ℚ 2) := by
  let G : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
  let e0 : TypeAZigzagAlgebra ℚ 2 := vertexIdem ℚ G 0
  let Θ : TypeAZigzagAlgebra ℚ 2 →ₗ[ℚ] TypeAZigzagAlgebra ℚ 2 :=
    LinearMap.mulLeft ℚ e0 - LinearMap.mulRight ℚ e0
  have hder : Θ ∈ derivationLieAlgebra ℚ (TypeAZigzagAlgebra ℚ 2) := by
    rw [mem_derivationLieAlgebra]
    intro a b
    simp only [Θ, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_sub, sub_mul, mul_assoc]
    abel
  refine ⟨isTree_pathGraph_of_one_le (by omega), by norm_num, Θ, fun h0 ↦ ?_,
    isJordanDerivation_of_mem_derivationLieAlgebra hder, hder⟩
  have hadj : G.Adj 0 1 := typeAAdj (n := 2) 0
  have hΘα : Θ (arrowGen ℚ G hadj) = arrowGen ℚ G hadj := by
    simp [Θ, e0, arrowGen_mul_vertexIdem_of_ne ℚ G hadj hadj.ne]
  have hc : arrowCoord ℚ G hadj (Θ (arrowGen ℚ G hadj)) = 0 := by simp [h0]
  rw [hΘα, arrowCoord_arrowGen_self] at hc
  exact one_ne_zero hc

end FieldNotCharTwo

section CharacteristicTwoCounterexample

/-- For every vertex $i_0 \in V$, the coordinate functional `vertexCoord K G i₀` is multiplicative
on $Z(G)$. -/
theorem vertexCoord_mul (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)
    (i₀ : V) (a b : zigzagAlgebra K G) :
    vertexCoord K G i₀ (a * b) = vertexCoord K G i₀ a * vertexCoord K G i₀ b := by
  classical
  let φ := vertexCoord K G i₀
  have hL {x : zigzagAlgebra K G}
      (hV : ∀ j : V, φ (x * vertexIdem K G j) = φ x * φ (vertexIdem K G j))
      (hA : ∀ {u v : V} (h : G.Adj u v), φ (x * arrowGen K G h) = φ x * φ (arrowGen K G h))
      (hC : ∀ j : V, φ (x * cycleGen K G j) = φ x * φ (cycleGen K G j))
      (y : zigzagAlgebra K G) : φ (x * y) = φ x * φ y := by
    simpa using DFunLike.congr_fun
      (linearMap_ext_generators K G (f := φ.comp (LinearMap.mulLeft K x))
        (g := (LinearMap.mulLeft K (φ x)).comp φ) hV hA hC) y
  have hRight (y : zigzagAlgebra K G) :
      φ.comp (LinearMap.mulRight K y) = (LinearMap.mulRight K (φ y)).comp φ :=
    linearMap_ext_generators K G
      (fun i ↦ by
        refine hL (fun j ↦ ?_) (fun _ ↦ by simp [φ, vertexIdem_mul_arrowGen, apply_ite])
          (fun _ ↦ by simp [φ, vertexIdem_mul_cycleGen, apply_ite]) y
        rw [vertexIdem_mul_vertexIdem]; split_ifs with hij
        · subst hij; by_cases hi₀i : i₀ = i <;> simp [φ, vertexCoord_vertexIdem, hi₀i]
        · by_cases hi₀i : i₀ = i
          · subst hi₀i; simp [φ, vertexCoord_vertexIdem_of_ne K G hij]
          · simp [φ, vertexCoord_vertexIdem_of_ne K G hi₀i])
      (fun h ↦ hL (fun _ ↦ by simp [φ, arrowGen_mul_vertexIdem, apply_ite])
        (fun _ ↦ by simp [φ, arrowGen_mul_arrowGen, apply_ite]) (fun _ ↦ by simp [φ]) y)
      (fun i ↦ hL (fun _ ↦ by simp [φ, cycleGen_mul_vertexIdem, apply_ite])
        (fun _ ↦ by simp [φ]) (fun _ ↦ by simp [φ]) y)
  simpa [φ] using DFunLike.congr_fun (hRight b) a

/-- Over any nontrivial commutative ring $K$ with $(2 : K) = 0$ and any nonempty finite simple
graph $G$, there exists a $K$-linear Jordan derivation of $Z(G)$ that is not a derivation. -/
theorem exists_isJordanDerivation_not_mem_derivationLieAlgebra_of_two_eq_zero
    {K : Type*} [CommRing K] [Nontrivial K] (h2 : (2 : K) = 0)
    {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G,
      IsJordanDerivation K Θ ∧ Θ ∉ derivationLieAlgebra K (zigzagAlgebra K G) := by
  let i₀ : V := Classical.arbitrary V
  let Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G :=
    (vertexCoord K G i₀).smulRight (cycleGen K G i₀)
  have htwo_smul : ∀ z : zigzagAlgebra K G, z + z = 0 := fun z ↦ by
    rw [← two_smul K z, h2, zero_smul]
  have hcenter : ∀ z : zigzagAlgebra K G, z * cycleGen K G i₀ = cycleGen K G i₀ * z :=
    Subalgebra.mem_center_iff.mp (cycleGen_mem_center K G i₀)
  refine ⟨Θ, fun a b ↦ ?_, fun hder ↦ ?_⟩
  · have hL : Θ (jordanMul a b) = 0 := by
      simp only [Θ, LinearMap.smulRight_apply, jordanMul_apply, map_add, vertexCoord_mul]
      rw [mul_comm (vertexCoord K G i₀ b)]; exact htwo_smul _
    have hR1 : jordanMul (Θ a) b = 0 := by
      rw [show Θ a = vertexCoord K G i₀ a • cycleGen K G i₀ from rfl, smul_jordanMul,
        jordanMul_apply, hcenter b, htwo_smul, smul_zero]
    have hR2 : jordanMul a (Θ b) = 0 := by
      rw [show Θ b = vertexCoord K G i₀ b • cycleGen K G i₀ from rfl, jordanMul_smul,
        jordanMul_apply, hcenter a, htwo_smul, smul_zero]
    rw [hL, hR1, hR2, add_zero]
  · rw [mem_derivationLieAlgebra] at hder
    have he := hder (vertexIdem K G i₀) (vertexIdem K G i₀)
    simp only [Θ, LinearMap.smulRight_apply, vertexIdem_mul_self, vertexCoord_vertexIdem_self,
      one_smul, cycleGen_mul_vertexIdem_self, vertexIdem_mul_cycleGen_self] at he
    rw [htwo_smul] at he
    have hc := congrArg (cycleCoord K G i₀) he
    simp only [cycleCoord_cycleGen_self, map_zero] at hc
    exact one_ne_zero hc

/-- Concrete characteristic-$2$ counterexample on `TypeAZigzagAlgebra (ZMod 2) 2` (the connected
$2$-vertex tree $A_2$ over the field $\mathbb{F}_2$): there exists a Jordan derivation that is not
a derivation. -/
theorem exists_isJordanDerivation_not_derivation_typeA2_zmod2 :
    ∃ Θ : TypeAZigzagAlgebra (ZMod 2) 2 →ₗ[ZMod 2] TypeAZigzagAlgebra (ZMod 2) 2,
      IsJordanDerivation (ZMod 2) Θ ∧
        Θ ∉ derivationLieAlgebra (ZMod 2) (TypeAZigzagAlgebra (ZMod 2) 2) :=
  exists_isJordanDerivation_not_mem_derivationLieAlgebra_of_two_eq_zero (by decide)
    (SimpleGraph.pathGraph 2)

end CharacteristicTwoCounterexample

end JordanDerivations

end Papers.arxiv_2303_00349
