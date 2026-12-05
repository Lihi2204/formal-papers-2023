module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.Defs
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule

/-!
# Representations of Nijenhuis Left Leibniz Algebras

This module formalizes Section 3 of Bibhash Mondal and Ripan Saha, *Nijenhuis operators on Leibniz
algebras* (`arXiv:2306.06428v1`), defining representations (bimodules) of Nijenhuis left Leibniz
`R`-algebras and proving that every representation `(V, l_V, r_V, N_V)` of `(L, ⁅·, ·⁆, N)` induces
a deformed representation `(V, l'_V, r'_V, N_V)` of the deformed Nijenhuis left Leibniz algebra
`DeformedNijenhuisLeibniz hN`.

## Main declarations

- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule`: bundled representation of a Nijenhuis left
  Leibniz `R`-algebra `(L, N)` on an `R`-module `V`.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.trivial`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.adjoint`: trivial and adjoint representations
  of a Nijenhuis left Leibniz algebra.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedRact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.op_deformedLact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.op_deformedRact`: deformed left and right
  `R`-bilinear actions `l'_V` and `r'_V` and their operator intertwining identities.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact_deformedLact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact_deformedRact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedRact_nijenhuisBracket`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformed`: deformed Leibniz bimodule axioms
  and the induced representation over `DeformedNijenhuisLeibniz hN`.

## Source correspondence

- `main.tex`, `\label{chap3}` (lines 292–306):
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.trivial`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.adjoint`.
- `main.tex`, `\label{prop coh}` (lines 308–403):
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedRact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact_deformedLact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedLact_deformedRact`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformedRact_nijenhuisBracket`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.deformed`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

universe u v w

/-- A representation (bimodule) of a Nijenhuis left Leibniz `R`-algebra `(L, N)` on an `R`-module
`V` consists of a Leibniz bimodule structure `(lact, ract)` together with an `R`-linear operator
`op : V →ₗ[R] V` satisfying the left and right Nijenhuis compatibility identities. -/
@[ext]
structure NijenhuisLeibnizBimodule (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (N : L →ₗ[R] L) extends LeibnizBimodule R L V where
  /-- Distinguished `R`-linear operator `N_V : V →ₗ[R] V` on the representation space. -/
  op : V →ₗ[R] V
  /-- Left Nijenhuis action compatibility
  `lact (N x) (op u) = op (lact (N x) u + lact x (op u) - op (lact x u))`. -/
  lact_op : ∀ (x : L) (u : V),
    lact (N x) (op u) = op (lact (N x) u + lact x (op u) - op (lact x u))
  /-- Right Nijenhuis action compatibility
  `ract (op u) (N x) = op (ract (op u) x + ract u (N x) - op (ract u x))`. -/
  ract_op : ∀ (u : V) (x : L),
    ract (op u) (N x) = op (ract (op u) x + ract u (N x) - op (ract u x))

namespace NijenhuisLeibnizBimodule

section BasicAndDeformed

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

variable (R L V) in
/-- The trivial Nijenhuis Leibniz bimodule structure on `V` equipped with vanishing actions and any
`R`-linear operator `opV : V →ₗ[R] V`. -/
def trivial (N : L →ₗ[R] L) (opV : V →ₗ[R] V) : NijenhuisLeibnizBimodule R L V N where
  toLeibnizBimodule := LeibnizBimodule.trivial R L V
  op := opV
  lact_op _ _ := by simp
  ract_op _ _ := by simp

@[simp] theorem trivial_toLeibnizBimodule (N : L →ₗ[R] L) (opV : V →ₗ[R] V) :
    (trivial R L V N opV).toLeibnizBimodule = LeibnizBimodule.trivial R L V := rfl

@[simp] theorem trivial_op (N : L →ₗ[R] L) (opV : V →ₗ[R] V) :
    (trivial R L V N opV).op = opV := rfl

/-- `NijenhuisLeibnizBimodule R L V N` is inhabited by the trivial representation with `op = 0`. -/
instance instInhabited (N : L →ₗ[R] L) : Inhabited (NijenhuisLeibnizBimodule R L V N) :=
  ⟨trivial R L V N 0⟩

/-- Every Nijenhuis left Leibniz algebra `(L, N)` carries its adjoint Nijenhuis Leibniz bimodule
structure with `toLeibnizBimodule = LeibnizBimodule.adjoint R L` and `op = N`. -/
def adjoint (hN : IsNijenhuisOp N) : NijenhuisLeibnizBimodule R L L N where
  toLeibnizBimodule := LeibnizBimodule.adjoint R L
  op := N
  lact_op x u := hN.map_lie_eq x u
  ract_op u x := hN.map_lie_eq u x

@[simp] theorem adjoint_toLeibnizBimodule (hN : IsNijenhuisOp N) :
    (adjoint hN).toLeibnizBimodule = LeibnizBimodule.adjoint R L := rfl

@[simp] theorem adjoint_op (hN : IsNijenhuisOp N) :
    (adjoint hN).op = N := rfl

theorem adjoint_lact_apply (hN : IsNijenhuisOp N) (x y : L) :
    (adjoint hN).lact x y = ⁅x, y⁆ := rfl

theorem adjoint_ract_apply (hN : IsNijenhuisOp N) (x y : L) :
    (adjoint hN).ract x y = ⁅x, y⁆ := rfl

/-- Deformed left `R`-bilinear action `l'_V(x, u) = lact (N x) u - op (lact x u) + lact x (op u)`
associated to a Nijenhuis Leibniz bimodule `B`. -/
def deformedLact (B : NijenhuisLeibnizBimodule R L V N) : L →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun x u ↦ B.lact (N x) u - B.op (B.lact x u) + B.lact x (B.op u))
    (fun x₁ x₂ u ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c x u ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun x u₁ u₂ ↦ by simp only [map_add]; abel)
    (fun c x u ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Evaluating `B.deformedLact x u` gives `B.lact (N x) u - B.op (B.lact x u) + B.lact x (B.op u)`.
-/
@[simp, grind =] theorem deformedLact_apply (B : NijenhuisLeibnizBimodule R L V N) (x : L)
    (u : V) : B.deformedLact x u = B.lact (N x) u - B.op (B.lact x u) + B.lact x (B.op u) :=
  rfl

/-- Deformed right `R`-bilinear action `r'_V(u, x) = ract u (N x) - op (ract u x) + ract (op u) x`
associated to a Nijenhuis Leibniz bimodule `B`. -/
def deformedRact (B : NijenhuisLeibnizBimodule R L V N) : V →ₗ[R] L →ₗ[R] V :=
  LinearMap.mk₂ R (fun u x ↦ B.ract u (N x) - B.op (B.ract u x) + B.ract (B.op u) x)
    (fun u₁ u₂ x ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c u x ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun u x₁ x₂ ↦ by simp only [map_add]; abel)
    (fun c u x ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Evaluating `B.deformedRact u x` gives `B.ract u (N x) - B.op (B.ract u x) + B.ract (B.op u) x`.
-/
@[simp, grind =] theorem deformedRact_apply (B : NijenhuisLeibnizBimodule R L V N) (u : V)
    (x : L) : B.deformedRact u x = B.ract u (N x) - B.op (B.ract u x) + B.ract (B.op u) x :=
  rfl

/-- Applying `B.op` to `B.deformedLact x u` simplifies to `B.lact (N x) (B.op u)`. -/
theorem op_deformedLact (B : NijenhuisLeibnizBimodule R L V N) (x : L) (u : V) :
    B.op (B.deformedLact x u) = B.lact (N x) (B.op u) := by
  have heq :
      B.lact (N x) u - B.op (B.lact x u) + B.lact x (B.op u) =
        B.lact (N x) u + B.lact x (B.op u) - B.op (B.lact x u) := by
    abel
  rw [deformedLact_apply, heq, ← B.lact_op x u]

/-- Applying `B.op` to `B.deformedRact u x` simplifies to `B.ract (B.op u) (N x)`. -/
theorem op_deformedRact (B : NijenhuisLeibnizBimodule R L V N) (u : V) (x : L) :
    B.op (B.deformedRact u x) = B.ract (B.op u) (N x) := by
  have heq :
      B.ract u (N x) - B.op (B.ract u x) + B.ract (B.op u) x =
        B.ract (B.op u) x + B.ract u (N x) - B.op (B.ract u x) := by
    abel
  rw [deformedRact_apply, heq, ← B.ract_op u x]

/-- Left-left Leibniz derivation identity for `B.deformedLact` with respect to
`nijenhuisBracket N`. -/
theorem deformedLact_deformedLact (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x y : L) (u : V) :
    B.deformedLact x (B.deformedLact y u) =
      B.deformedLact (nijenhuisBracket N x y) u +
        B.deformedLact y (B.deformedLact x u) := by
  have expand_ll (a b : L) :
      B.deformedLact a (B.deformedLact b u) =
        B.lact (N a) (B.lact (N b) u) + B.lact (N a) (B.lact b (B.op u)) +
          B.lact a (B.lact (N b) (B.op u)) -
          B.op (B.lact (N a) (B.lact b u) + B.lact a (B.lact (N b) u) +
            B.lact a (B.lact b (B.op u))) +
          B.op (B.op (B.lact a (B.lact b u))) := by
    nth_rw 1 [deformedLact_apply]
    rw [B.op_deformedLact b u, deformedLact_apply]
    simp only [map_add, map_sub, B.lact_op a (B.lact b u)]
    abel
  have expand_br :
      B.deformedLact (nijenhuisBracket N x y) u =
        B.lact ⁅N x, N y⁆ u + B.lact ⁅x, N y⁆ (B.op u) + B.lact ⁅N x, y⁆ (B.op u) -
          B.op (B.lact ⁅x, N y⁆ u + B.lact ⁅N x, y⁆ u + B.lact ⁅x, y⁆ (B.op u)) +
          B.op (B.op (B.lact ⁅x, y⁆ u)) := by
    rw [deformedLact_apply, hN.map_nijenhuisBracket x y, nijenhuisBracket_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, B.lact_op ⁅x, y⁆ u]
    abel
  rw [expand_ll x y, expand_ll y x, expand_br, B.lact_lact (N x) (N y) u,
    B.lact_lact (N x) y (B.op u), B.lact_lact x (N y) (B.op u), B.lact_lact (N x) y u,
    B.lact_lact x (N y) u, B.lact_lact x y (B.op u), B.lact_lact x y u]
  simp only [map_add]
  abel

private lemma expand_deformedLact_deformedRact (B : NijenhuisLeibnizBimodule R L V N)
    (x y : L) (u : V) :
    B.deformedLact x (B.deformedRact u y) =
      B.lact (N x) (B.ract u (N y)) + B.lact (N x) (B.ract (B.op u) y) +
        B.lact x (B.ract (B.op u) (N y)) -
        B.op (B.lact (N x) (B.ract u y) + B.lact x (B.ract u (N y)) +
          B.lact x (B.ract (B.op u) y)) +
        B.op (B.op (B.lact x (B.ract u y))) := by
  rw [deformedLact_apply, B.op_deformedRact u y, deformedRact_apply]
  simp only [map_add, map_sub, B.lact_op x (B.ract u y)]
  abel

private lemma expand_deformedRact_nijenhuisBracket (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x y : L) (u : V) :
    B.deformedRact u (nijenhuisBracket N x y) =
      B.ract u ⁅N x, N y⁆ + B.ract (B.op u) ⁅x, N y⁆ + B.ract (B.op u) ⁅N x, y⁆ -
        B.op (B.ract u ⁅x, N y⁆ + B.ract u ⁅N x, y⁆ + B.ract (B.op u) ⁅x, y⁆) +
        B.op (B.op (B.ract u ⁅x, y⁆)) := by
  rw [deformedRact_apply, hN.map_nijenhuisBracket x y, nijenhuisBracket_apply]
  simp only [map_add, map_sub, B.ract_op u ⁅x, y⁆]
  abel

/-- Left-right Leibniz derivation identity for `(B.deformedLact, B.deformedRact)` with respect to
`nijenhuisBracket N`. -/
theorem deformedLact_deformedRact (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x y : L) (u : V) :
    B.deformedLact x (B.deformedRact u y) =
      B.deformedRact (B.deformedLact x u) y +
        B.deformedRact u (nijenhuisBracket N x y) := by
  have expand_rl :
      B.deformedRact (B.deformedLact x u) y =
        B.ract (B.lact (N x) u) (N y) + B.ract (B.lact x (B.op u)) (N y) +
          B.ract (B.lact (N x) (B.op u)) y -
          B.op (B.ract (B.lact x u) (N y) + B.ract (B.lact (N x) u) y +
            B.ract (B.lact x (B.op u)) y) +
          B.op (B.op (B.ract (B.lact x u) y)) := by
    rw [deformedRact_apply, B.op_deformedLact x u, deformedLact_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      B.ract_op (B.lact x u) y]
    abel
  rw [expand_deformedLact_deformedRact B x y u, expand_rl,
    expand_deformedRact_nijenhuisBracket B hN x y u, B.lact_ract (N x) (N y) u,
    B.lact_ract (N x) y (B.op u), B.lact_ract x (N y) (B.op u), B.lact_ract (N x) y u,
    B.lact_ract x (N y) u, B.lact_ract x y (B.op u), B.lact_ract x y u]
  simp only [map_add]
  abel

/-- Right bracket expansion identity for `(B.deformedLact, B.deformedRact)` with respect to
`nijenhuisBracket N`. -/
theorem deformedRact_nijenhuisBracket (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x y : L) (u : V) :
    B.deformedRact u (nijenhuisBracket N x y) =
      B.deformedRact (B.deformedRact u x) y + B.deformedLact x (B.deformedRact u y) := by
  have expand_rr :
      B.deformedRact (B.deformedRact u x) y =
        B.ract (B.ract u (N x)) (N y) + B.ract (B.ract (B.op u) x) (N y) +
          B.ract (B.ract (B.op u) (N x)) y -
          B.op (B.ract (B.ract u x) (N y) + B.ract (B.ract u (N x)) y +
            B.ract (B.ract (B.op u) x) y) +
          B.op (B.op (B.ract (B.ract u x) y)) := by
    nth_rw 1 [deformedRact_apply]
    rw [B.op_deformedRact u x, deformedRact_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      B.ract_op (B.ract u x) y]
    abel
  rw [expand_deformedRact_nijenhuisBracket B hN x y u, expand_rr,
    expand_deformedLact_deformedRact B x y u, B.ract_lie (N x) (N y) u,
    B.ract_lie x (N y) (B.op u), B.ract_lie (N x) y (B.op u), B.ract_lie x (N y) u,
    B.ract_lie (N x) y u, B.ract_lie x y (B.op u), B.ract_lie x y u]
  simp only [map_add]
  abel

/-- Every Nijenhuis Leibniz bimodule `B` over `(L, N)` induces a deformed Nijenhuis Leibniz
bimodule `(V, deformedLact, deformedRact, B.op)` over
`(DeformedNijenhuisLeibniz hN, deformedOp hN)`. -/
def deformed (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N) :
    NijenhuisLeibnizBimodule R (DeformedNijenhuisLeibniz hN) V
      (DeformedNijenhuisLeibniz.deformedOp hN) where
  lact := B.deformedLact.comp (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap
  ract := LinearMap.flip <|
    (LinearMap.flip B.deformedRact).comp (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap
  op := B.op
  lact_lact x y u := B.deformedLact_deformedLact hN x.val y.val u
  lact_ract x y u := B.deformedLact_deformedRact hN x.val y.val u
  ract_lie x y u := B.deformedRact_nijenhuisBracket hN x.val y.val u
  lact_op x u := by
    change B.deformedLact (N x.val) (B.op u) =
      B.op (B.deformedLact (N x.val) u + B.deformedLact x.val (B.op u) -
        B.op (B.deformedLact x.val u))
    simp only [deformedLact_apply, B.lact_op (N x.val) u, B.lact_op x.val u,
      B.lact_op x.val (B.op u), map_add, map_sub]
    abel
  ract_op u x := by
    change B.deformedRact (B.op u) (N x.val) =
      B.op (B.deformedRact (B.op u) x.val + B.deformedRact u (N x.val) -
        B.op (B.deformedRact u x.val))
    simp only [deformedRact_apply, B.ract_op u (N x.val), B.ract_op u x.val,
      B.ract_op (B.op u) x.val, map_add, map_sub]
    abel

@[simp] theorem deformed_op (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) :
    (B.deformed hN).op = B.op := rfl

@[simp] theorem deformed_lact_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x : DeformedNijenhuisLeibniz hN) (u : V) :
    (B.deformed hN).lact x u = B.deformedLact x.val u := rfl

@[simp] theorem deformed_ract_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (u : V) (x : DeformedNijenhuisLeibniz hN) :
    (B.deformed hN).ract u x = B.deformedRact u x.val := rfl

end BasicAndDeformed

end NijenhuisLeibnizBimodule

end Papers.arxiv_2306_06428
