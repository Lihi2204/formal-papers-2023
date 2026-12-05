module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarCategory.AdditiveHull
public import PaperLib.Analysis.CStarCategory.Basic
public import PaperLib.Analysis.CStarCategory.IdempotentCompletion
public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2306_08449.Net

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Covariant 1-Cocycles and the $C^*$-Category $Z^1_c(\mathcal{A}_K)$

Formalization of Sections 3.1 and 3.2 of *Where Charged Sectors
are Localizable: A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean
axioms.

## Main declarations

* `CovariantCocycle`, `CovariantCocycle.roberts`, `CovariantCocycle.evalPath`,
  `CovariantCocycle.transporter`, `CovariantCocycle.vertexOp`,
  `CovariantCocycle.evalPath_smul_mul_rep_mul_vertexOp`
* `Intertwiner`, `Intertwiner.id`, `Intertwiner.comp`, `Intertwiner.star`,
  `Intertwiner.norm_app_eq`
* `covariantCocycleBanach`, `covariantCocycleCStarCategory`,
  `instHasIdentitiesCovariantCocycle`, `instCategoryCovariantCocycle`
* `unitCocycle`, `CovariantCocycle.IsIrreducible`, `isIrreducible_unitCocycle`
* `exists_subobject_of_isStarProjection`, `splitsProjection_of_isStarProjection`,
  `exists_directSum_of_hasNonTrivialLocalAlgebras`, `isDirectSum_of_hasNonTrivialLocalAlgebras`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Covariant 1-cocycles and path extension -/

/-- A covariant 1-cocycle `X` on an observable net `net`, assigning to each `(g, b)` in
`P × Simplex1 K` a unitary operator `X.op g b ∈ 𝒜(|b|)` satisfying the covariant 1-cocycle
equation `X_{∂₁ c}(σ g) = α_g⁻¹(X_{g • ∂₀ c}(σ)) X_{∂₂ c}(g)` for `c ∈ Σ₂(K)`. -/
@[ext]
structure CovariantCocycle {K : Type uK} {P : Type uP} {H : Type uH}
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : ObservableNet K P H) where
  /-- Operator `X_b(g) ∈ 𝒜(|b|)`. -/
  op : P → Simplex1 K → (H →L[ℂ] H)
  /-- Local algebra membership `X_b(g) ∈ 𝒜(|b|)`. -/
  op_mem_alg : ∀ (g : P) (b : Simplex1 K), op g b ∈ net.alg b.supp
  /-- Left unitarity `X_b(g)^* X_b(g) = 1`. -/
  star_op_mul_op : ∀ (g : P) (b : Simplex1 K), star (op g b) * op g b = 1
  /-- Right unitarity `X_b(g) X_b(g)^* = 1`. -/
  op_mul_star_op : ∀ (g : P) (b : Simplex1 K), op g b * star (op g b) = 1
  /-- Covariant 1-cocycle identity on 2-simplices. -/
  cocycle_eq : ∀ (c : Simplex2 K) (σ g : P),
    op (σ * g) c.d1 = net.autInv g (op σ (g • c.d0)) * op g c.d2

namespace CovariantCocycle

section Basic
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Construct a `CovariantCocycle` from a `unitary`-valued field on `P × Simplex1 K`. -/
def ofUnitary (val : P → Simplex1 K → unitary (H →L[ℂ] H))
    (hmem : ∀ (g : P) (b : Simplex1 K), (val g b : H →L[ℂ] H) ∈ net.alg b.supp)
    (hcocycle : ∀ (c : Simplex2 K) (σ g : P),
      (val (σ * g) c.d1 : H →L[ℂ] H) =
        net.autInv g (val σ (g • c.d0) : H →L[ℂ] H) * (val g c.d2 : H →L[ℂ] H)) :
    CovariantCocycle net where
  op g b := (val g b : H →L[ℂ] H)
  op_mem_alg := hmem
  star_op_mul_op g b := Unitary.coe_star_mul_self (val g b)
  op_mul_star_op g b := Unitary.coe_mul_star_self (val g b)
  cocycle_eq := hcocycle

variable (X : CovariantCocycle net)

@[simp]
theorem op_mem_unitary (g : P) (b : Simplex1 K) : X.op g b ∈ unitary (H →L[ℂ] H) :=
  Unitary.mem_iff.mpr ⟨X.star_op_mul_op g b, X.op_mul_star_op g b⟩

/-- `X.op g b` bundled as an element of `unitary (H →L[ℂ] H)`. -/
def unitaryOp (g : P) (b : Simplex1 K) : unitary (H →L[ℂ] H) :=
  ⟨X.op g b, X.op_mem_unitary g b⟩

@[simp] theorem coe_unitaryOp (g : P) (b : Simplex1 K) :
    (X.unitaryOp g b : H →L[ℂ] H) = X.op g b := rfl

@[simp] theorem norm_op [Nontrivial H] (g : P) (b : Simplex1 K) : ‖X.op g b‖ = 1 :=
  CStarRing.norm_coe_unitary (X.unitaryOp g b)

theorem op_mem_globalVN (g : P) (b : Simplex1 K) : X.op g b ∈ net.globalVN :=
  net.mem_globalVN_of_mem (X.op_mem_alg g b)

theorem op_mem_globalCStar (g : P) (b : Simplex1 K) : X.op g b ∈ net.globalCStar :=
  net.mem_globalCStar_of_mem (X.op_mem_alg g b)

/-- The underlying Roberts 1-cocycle `X_b := X_b(1)`. -/
def roberts (b : Simplex1 K) : H →L[ℂ] H := X.op 1 b

theorem roberts_def (b : Simplex1 K) : X.roberts b = X.op 1 b := rfl
theorem roberts_mem_alg (b : Simplex1 K) : X.roberts b ∈ net.alg b.supp := X.op_mem_alg 1 b
theorem star_roberts_mul_self (b : Simplex1 K) : star (X.roberts b) * X.roberts b = 1 :=
  X.star_op_mul_op 1 b
theorem roberts_mul_star_self (b : Simplex1 K) : X.roberts b * star (X.roberts b) = 1 :=
  X.op_mul_star_op 1 b
@[simp] theorem roberts_mem_unitary (b : Simplex1 K) : X.roberts b ∈ unitary (H →L[ℂ] H) :=
  X.op_mem_unitary 1 b
theorem roberts_mem_globalVN (b : Simplex1 K) : X.roberts b ∈ net.globalVN :=
  X.op_mem_globalVN 1 b
theorem roberts_mem_globalCStar (b : Simplex1 K) : X.roberts b ∈ net.globalCStar :=
  X.op_mem_globalCStar 1 b

/-- Roberts 1-cocycle equation `X_{∂₀ c} X_{∂₂ c} = X_{∂₁ c}`. -/
theorem roberts_cocycle (c : Simplex2 K) :
    X.roberts c.d0 * X.roberts c.d2 = X.roberts c.d1 := by
  have h := X.cocycle_eq c 1 1
  simp only [mul_one, one_smul, ObservableNet.autInv_one] at h
  exact h.symm

/-- Extension of the Roberts cocycle `X.roberts` along a simplicial path `p : a → o`. -/
def evalPath : {a o : K} → CausalPath K a o → (H →L[ℂ] H)
  | _, _, .single b => X.roberts b
  | _, _, .step b p => X.roberts b * evalPath p

@[simp] theorem evalPath_single (b : Simplex1 K) :
    X.evalPath (.single b) = X.roberts b := rfl

@[simp] theorem evalPath_step {a : K} (b : Simplex1 K) (p : CausalPath K a b.d1) :
    X.evalPath (.step b p) = X.roberts b * X.evalPath p := rfl

@[simp] theorem evalPath_cast {a a' o o' : K} (ha : a = a') (ho : o = o')
    (p : CausalPath K a o) : X.evalPath (p.cast ha ho) = X.evalPath p := by
  subst ha ho; rfl

@[simp]
theorem evalPath_comp {a o o' : K} (q : CausalPath K o o') (p : CausalPath K a o) :
    X.evalPath (q.comp p) = X.evalPath q * X.evalPath p := by
  induction q with
  | single _ => rfl
  | step b q ih => rw [CausalPath.comp_step, evalPath_step, evalPath_step, ih, mul_assoc]

@[simp]
theorem evalPath_mem_unitary {a o : K} (p : CausalPath K a o) :
    X.evalPath p ∈ unitary (H →L[ℂ] H) := by
  induction p with
  | single b => exact X.roberts_mem_unitary b
  | step b p ih => exact mul_mem (X.roberts_mem_unitary b) ih

theorem star_evalPath_mul {a o : K} (p : CausalPath K a o) :
    star (X.evalPath p) * X.evalPath p = 1 :=
  Unitary.coe_star_mul_self ⟨X.evalPath p, X.evalPath_mem_unitary p⟩

theorem evalPath_mul_star {a o : K} (p : CausalPath K a o) :
    X.evalPath p * star (X.evalPath p) = 1 :=
  Unitary.coe_mul_star_self ⟨X.evalPath p, X.evalPath_mem_unitary p⟩

theorem evalPath_mem_globalVN {a o : K} (p : CausalPath K a o) :
    X.evalPath p ∈ net.globalVN := by
  induction p with
  | single b => exact X.roberts_mem_globalVN b
  | step b _ ih => exact mul_mem (X.roberts_mem_globalVN b) ih

theorem evalPath_mem_globalCStar {a o : K} (p : CausalPath K a o) :
    X.evalPath p ∈ net.globalCStar := by
  induction p with
  | single b => exact X.roberts_mem_globalCStar b
  | step b _ ih => exact mul_mem (X.roberts_mem_globalCStar b) ih

theorem evalPath_mem_alg_of_inSet_le {c a o : K} {p : CausalPath K a o}
    (hp : p.InSet { x | x ≤ c }) : X.evalPath p ∈ net.alg c := by
  induction p with
  | single b => exact net.isotony hp (X.roberts_mem_alg b)
  | step b _ ih => exact mul_mem (net.isotony hp.1 (X.roberts_mem_alg b)) (ih hp.2)

theorem commute_of_inSet_perp {c a o : K} {p : CausalPath K a o}
    (hp : p.InSet { x | CausalPoset.perp x c }) {A : H →L[ℂ] H} (hA : A ∈ net.alg c) :
    X.evalPath p * A = A * X.evalPath p := by
  induction p with
  | single b => exact net.causality_comm hp (X.roberts_mem_alg b) hA
  | step b _ ih =>
    rw [evalPath_step, mul_assoc, ih hp.2, ← mul_assoc,
      net.causality_comm hp.1 (X.roberts_mem_alg b) hA, mul_assoc]

@[simp]
theorem evalPath_pairPath (c : Simplex2 K) : X.evalPath c.pairPath = X.roberts c.d1 := by
  change X.evalPath ((CausalPath.step c.d0
    ((CausalPath.single c.d2).cast rfl c.d1_d0.symm)).cast c.d1_d1.symm c.d0_d0) = _
  rw [evalPath_cast, evalPath_step, evalPath_cast, evalPath_single]
  exact X.roberts_cocycle c

theorem evalPath_eq_of_elemDeform {a o : K} {p q : CausalPath K a o}
    (h : CausalPath.ElemDeform p q) : X.evalPath p = X.evalPath q := by
  induction h with
  | single_expand c => exact (X.evalPath_pairPath c).symm
  | single_contract c => exact X.evalPath_pairPath c
  | step_expand _ _ => rw [evalPath_step, evalPath_comp, evalPath_pairPath]
  | step_contract _ _ => rw [evalPath_comp, evalPath_pairPath, evalPath_step]
  | step_tail _ _ ih => rw [evalPath_step, evalPath_step, ih]

theorem evalPath_eq_of_homotopic {a o : K} {p q : CausalPath K a o}
    (h : CausalPath.Homotopic p q) : X.evalPath p = X.evalPath q :=
  Relation.EqvGen.rec (motive := fun x y _ => X.evalPath x = X.evalPath y)
    (fun _ _ h => X.evalPath_eq_of_elemDeform h) (fun _ => rfl)
    (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ => Eq.trans)
    ((CausalPath.homotopic_def p q).mp h)

/-- By **K7** (simple connectedness), `X.evalPath p` depends only on the endpoints of `p`. -/
theorem evalPath_eq_of_endpoints {a o : K} (p q : CausalPath K a o) :
    X.evalPath p = X.evalPath q :=
  X.evalPath_eq_of_homotopic (CausalPoset.k7 p q)

/-- For any degenerate 1-simplex `b` (`∂₁ b = ∂₀ b`), `X_b(1) = 1`. -/
@[simp]
theorem roberts_eq_one_of_isDegenerate {b : Simplex1 K} (hb : b.IsDegenerate) :
    X.roberts b = 1 := by
  have hmul : X.roberts b * X.roberts b = X.roberts b :=
    X.roberts_cocycle (Simplex2.mkDegenSupport hb rfl le_rfl)
  have h1 : X.roberts b * (X.roberts b * star (X.roberts b)) = 1 := by
    rw [← mul_assoc, hmul, X.roberts_mul_star_self]
  simpa [X.roberts_mul_star_self] using h1

@[simp]
theorem evalPath_loop_eq_one {o : K} (p : CausalPath K o o) : X.evalPath p = 1 := by
  rw [X.evalPath_eq_of_endpoints p (CausalPath.single (Simplex1.degen o)), evalPath_single]
  exact X.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen o)

@[simp]
theorem evalPath_rev {a o : K} (p : CausalPath K a o) :
    X.evalPath p.rev = star (X.evalPath p) := by
  have hloop : X.evalPath p.rev * X.evalPath p = 1 := by
    rw [← evalPath_comp]; exact X.evalPath_loop_eq_one _
  calc X.evalPath p.rev = (X.evalPath p.rev * X.evalPath p) * star (X.evalPath p) := by
        rw [mul_assoc, X.evalPath_mul_star, mul_one]
    _ = star (X.evalPath p) := by rw [hloop, one_mul]

/-- Canonical charge transporter `X(a → o) := X.evalPath p` for any path `p : a → o`,
well-defined by **K6** and **K7**. -/
noncomputable def transporter (a o : K) : H →L[ℂ] H :=
  X.evalPath (CausalPoset.k6_total a o).some

theorem evalPath_eq_transporter {a o : K} (p : CausalPath K a o) :
    X.evalPath p = X.transporter a o :=
  X.evalPath_eq_of_endpoints p _

@[simp] theorem transporter_single (b : Simplex1 K) : X.transporter b.d1 b.d0 = X.roberts b :=
  (X.evalPath_eq_transporter (CausalPath.single b)).symm

@[simp] theorem transporter_self (o : K) : X.transporter o o = 1 :=
  (X.evalPath_eq_transporter (CausalPath.single (Simplex1.degen o))).symm.trans
    (X.evalPath_loop_eq_one _)

@[simp]
theorem star_transporter (a o : K) : star (X.transporter a o) = X.transporter o a := by
  let p := (CausalPoset.k6_total a o).some
  rw [← X.evalPath_eq_transporter p, ← X.evalPath_rev p, X.evalPath_eq_transporter p.rev]

@[simp]
theorem transporter_comp (a o' o : K) :
    X.transporter o' o * X.transporter a o' = X.transporter a o := by
  let p := (CausalPoset.k6_total a o').some; let q := (CausalPoset.k6_total o' o).some
  rw [← X.evalPath_eq_transporter p, ← X.evalPath_eq_transporter q, ← evalPath_comp,
    X.evalPath_eq_transporter (q.comp p)]

@[simp] theorem transporter_mem_unitary (a o : K) : X.transporter a o ∈ unitary (H →L[ℂ] H) :=
  X.evalPath_mem_unitary _
theorem star_transporter_mul (a o : K) :
    star (X.transporter a o) * X.transporter a o = 1 := X.star_evalPath_mul _
theorem transporter_mul_star (a o : K) :
    X.transporter a o * star (X.transporter a o) = 1 := X.evalPath_mul_star _
theorem transporter_mem_globalVN (a o : K) : X.transporter a o ∈ net.globalVN :=
  X.evalPath_mem_globalVN _
theorem transporter_mem_globalCStar (a o : K) : X.transporter a o ∈ net.globalCStar :=
  X.evalPath_mem_globalCStar _

@[simp]
theorem evalPath_smul (g : P) {a o : K} (p : CausalPath K a o) :
    X.evalPath (p.smul g) = X.transporter (g • a) (g • o) :=
  X.evalPath_eq_transporter (p.smul g)

/-! ### Degenerate vertex operators (`eq. b:5a`) and Lemma `b:6` -/

/-- The vertex unitary `X_o(g) := X_{σ₀(o)}(g) ∈ 𝒜(o)` attached to a 0-simplex `o` and `g ∈ P`. -/
def vertexOp (o : K) (g : P) : H →L[ℂ] H := X.op g (Simplex1.degen o)

theorem vertexOp_def (o : K) (g : P) : X.vertexOp o g = X.op g (Simplex1.degen o) := rfl
theorem vertexOp_mem_alg (o : K) (g : P) : X.vertexOp o g ∈ net.alg o :=
  X.op_mem_alg g (Simplex1.degen o)
theorem star_vertexOp_mul (o : K) (g : P) :
    star (X.vertexOp o g) * X.vertexOp o g = 1 := X.star_op_mul_op g (Simplex1.degen o)
theorem vertexOp_mul_star (o : K) (g : P) :
    X.vertexOp o g * star (X.vertexOp o g) = 1 := X.op_mul_star_op g (Simplex1.degen o)
@[simp] theorem vertexOp_mem_unitary (o : K) (g : P) :
    X.vertexOp o g ∈ unitary (H →L[ℂ] H) := X.op_mem_unitary g (Simplex1.degen o)
@[simp] theorem vertexOp_one (o : K) : X.vertexOp o 1 = 1 :=
  X.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen o)

/-- Any degenerate 1-simplex `b` satisfies `X_b(g) = X_{∂₀ b}(g)` independently of `|b|`. -/
theorem op_eq_vertexOp_of_isDegenerate {b : Simplex1 K} (hb : b.IsDegenerate) (g : P) :
    X.op g b = X.vertexOp b.d0 g := by
  have h := X.cocycle_eq (Simplex2.mkDegenSupport (b := Simplex1.degen b.d0) (b' := b)
    (Simplex1.isDegenerate_degen b.d0) rfl b.d0_le) g 1
  simpa [mul_one, one_smul, ObservableNet.autInv_one, ← roberts_def,
    X.roberts_eq_one_of_isDegenerate hb, ← vertexOp_def] using h

theorem vertexOp_mul (o : K) (σ g : P) :
    X.vertexOp o (σ * g) = net.autInv g (X.vertexOp (g • o) σ) * X.vertexOp o g :=
  X.cocycle_eq (Simplex2.mkDegenStart (Simplex1.degen o)) σ g

/-- Reversal cocycle identity `α_g⁻¹(X_{g • b̄}(1)) X_b(g) = X_{∂₁ b}(g)`. -/
theorem autInv_roberts_rev_mul_op (g : P) (b : Simplex1 K) :
    net.autInv g (X.roberts (g • b.rev)) * X.op g b = X.vertexOp b.d1 g := by
  have h := X.cocycle_eq (Simplex2.mkRevLeft b) 1 g
  simpa [one_mul, vertexOp_def, roberts_def] using h.symm

theorem star_op_eq_star_vertexOp_mul (g : P) (b : Simplex1 K) :
    star (X.op g b) = star (X.vertexOp b.d1 g) * net.autInv g (X.roberts (g • b.rev)) := by
  have h := congrArg (fun x => star (X.vertexOp b.d1 g) * x * star (X.op g b))
    (X.autInv_roberts_rev_mul_op g b)
  simpa [mul_assoc] using h.symm

private theorem roberts_smul_mul_repOp_mul_vertexOp (g : P) (b : Simplex1 K) :
    X.roberts (g • b) * net.repOp g * X.vertexOp b.d1 g =
      net.repOp g * X.vertexOp b.d0 g * X.roberts b := by
  have h1 := X.cocycle_eq (Simplex2.mkDegenRight b) 1 g
  rw [one_mul] at h1
  change X.op g b = net.autInv g (X.roberts (g • b)) *
    X.op g (Simplex1.degenWith b.d1 b.supp b.d1_le) at h1
  rw [X.op_eq_vertexOp_of_isDegenerate (Simplex1.isDegenerate_degenWith b.d1 b.supp b.d1_le) g]
    at h1
  have h1' : net.repOp g * X.op g b = X.roberts (g • b) * net.repOp g * X.vertexOp b.d1 g := by
    rw [h1, ← mul_assoc, net.repOp_mul_autInv]
  have h2 := X.cocycle_eq (Simplex2.mkDegenLeft b) g 1
  simp only [mul_one, one_smul, ObservableNet.autInv_one] at h2
  exact h1'.symm.trans (by rw [h2, mul_assoc]; rfl)

/-- **Lemma (`b:6`)**: for any path `p : a → o` and `g ∈ P`,
`X_{g • p} U(g) X_a(g) = U(g) X_o(g) X_p`. -/
theorem evalPath_smul_mul_rep_mul_vertexOp (g : P) :
    ∀ {a o : K} (p : CausalPath K a o),
      X.evalPath (p.smul g) * net.repOp g * X.vertexOp a g =
        net.repOp g * X.vertexOp o g * X.evalPath p
  | _, _, .single b => X.roberts_smul_mul_repOp_mul_vertexOp g b
  | a, _, .step b p => by
    have ih := evalPath_smul_mul_rep_mul_vertexOp g p
    simp only [CausalPath.smul_step, evalPath_step]
    rw [mul_assoc (X.roberts (g • b)), mul_assoc (X.roberts (g • b)), ih,
      ← mul_assoc _ _ (X.evalPath p), ← mul_assoc (X.roberts (g • b)),
      X.roberts_smul_mul_repOp_mul_vertexOp g b, mul_assoc, mul_assoc]

theorem transporter_smul_mul_rep_mul_vertexOp (g : P) (a o : K) :
    X.transporter (g • a) (g • o) * net.repOp g * X.vertexOp a g =
      net.repOp g * X.vertexOp o g * X.transporter a o := by
  obtain ⟨p⟩ := CausalPoset.k6_total a o
  simpa only [← X.evalPath_eq_transporter p, ← X.evalPath_smul g p] using
    X.evalPath_smul_mul_rep_mul_vertexOp g p

end Basic

end CovariantCocycle

/-! ### Intertwiners and the $C^*$-category $Z^1_c(\mathcal{A}_K)$ -/

/-- An intertwiner `t ∈ (X, Y)` between covariant 1-cocycles `X` and `Y`, given by a local field
`a ↦ t_a ∈ 𝒜(a)` satisfying `α_g⁻¹(t_{g • ∂₀ b}) X_b(g) = Y_b(g) t_{∂₁ b}`. -/
@[ext]
structure Intertwiner {K : Type uK} {P : Type uP} {H : Type uH}
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {net : ObservableNet K P H} (X Y : CovariantCocycle net) where
  /-- Local operator component `t_a ∈ 𝒜(a)`. -/
  app : K → (H →L[ℂ] H)
  /-- Local algebra membership `t_a ∈ 𝒜(a)`. -/
  mem_alg : ∀ a : K, app a ∈ net.alg a
  /-- Covariant intertwining relation `α_g⁻¹(t_{g • ∂₀ b}) X_b(g) = Y_b(g) t_{∂₁ b}`. -/
  intertwine : ∀ (g : P) (b : Simplex1 K),
    net.autInv g (app (g • b.d0)) * X.op g b = Y.op g b * app b.d1

namespace Intertwiner

section TransportAndNorm
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {X Y : CovariantCocycle net}

theorem intertwine_roberts (t : Intertwiner X Y) (b : Simplex1 K) :
    t.app b.d0 * X.roberts b = Y.roberts b * t.app b.d1 := by
  simpa [CovariantCocycle.roberts_def] using t.intertwine 1 b

theorem intertwine_evalPath (t : Intertwiner X Y) :
    ∀ {a o : K} (p : CausalPath K a o), t.app o * X.evalPath p = Y.evalPath p * t.app a
  | _, _, .single b => t.intertwine_roberts b
  | _, _, .step b p => by
    rw [CovariantCocycle.evalPath_step, ← mul_assoc, t.intertwine_roberts b, mul_assoc,
      t.intertwine_evalPath p, ← mul_assoc, ← CovariantCocycle.evalPath_step]

theorem app_eq_conj_evalPath (t : Intertwiner X Y) {a o : K} (p : CausalPath K a o) :
    t.app o = Y.evalPath p * t.app a * star (X.evalPath p) := by
  calc t.app o = (t.app o * X.evalPath p) * star (X.evalPath p) := by
        rw [mul_assoc, X.evalPath_mul_star, mul_one]
    _ = Y.evalPath p * t.app a * star (X.evalPath p) := by rw [t.intertwine_evalPath p]

theorem app_eq_conj_transporter (t : Intertwiner X Y) (a o : K) :
    t.app o = Y.transporter a o * t.app a * star (X.transporter a o) := by
  obtain ⟨p⟩ := CausalPoset.k6_total a o
  simpa only [← X.evalPath_eq_transporter p, ← Y.evalPath_eq_transporter p] using
    t.app_eq_conj_evalPath p

/-- Every intertwiner `t` has constant operator norm across `K`. -/
theorem norm_app_eq (t : Intertwiner X Y) (a o : K) : ‖t.app a‖ = ‖t.app o‖ := by
  obtain ⟨p⟩ := CausalPoset.k6_total a o
  rw [t.app_eq_conj_evalPath p,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (X.evalPath_mem_unitary p)),
    CStarRing.norm_mem_unitary_mul _ (Y.evalPath_mem_unitary p)]

/-- Two intertwiners `t, s ∈ (X, Y)` agreeing at a single 0-simplex `o` are equal everywhere. -/
theorem ext_at (o : K) {t s : Intertwiner X Y} (h : t.app o = s.app o) : t = s := by
  ext a
  obtain ⟨p⟩ := CausalPoset.k6_total o a
  rw [t.app_eq_conj_evalPath p, s.app_eq_conj_evalPath p, h]

end TransportAndNorm

end Intertwiner

section AlgebraicAndBanach
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {X Y : CovariantCocycle net}

/-- Zero intertwiner `(0)_a = 0` between covariant 1-cocycles. -/
scoped instance instZeroIntertwiner : Zero (Intertwiner X Y) :=
  ⟨⟨fun _ => 0, fun _ => zero_mem _, fun _ _ => by simp⟩⟩

/-- Pointwise sum of intertwiners between covariant 1-cocycles. -/
scoped instance instAddIntertwiner : Add (Intertwiner X Y) :=
  ⟨fun t s => ⟨fun a => t.app a + s.app a, fun a => add_mem (t.mem_alg a) (s.mem_alg a),
    fun g b => by
      simp only [ObservableNet.autInv_add, add_mul, mul_add, t.intertwine g b, s.intertwine g b]⟩⟩

/-- Pointwise negation of an intertwiner between covariant 1-cocycles. -/
scoped instance instNegIntertwiner : Neg (Intertwiner X Y) :=
  ⟨fun t => ⟨fun a => -t.app a, fun a => neg_mem (t.mem_alg a),
    fun g b => by simp only [ObservableNet.autInv_neg, neg_mul, mul_neg, t.intertwine g b]⟩⟩

/-- Complex scalar multiplication on intertwiners between covariant 1-cocycles. -/
scoped instance instSMulIntertwiner : SMul ℂ (Intertwiner X Y) :=
  ⟨fun c t => ⟨fun a => c • t.app a, fun a => SMulMemClass.smul_mem c (t.mem_alg a), fun g b => by
    simp only [ObservableNet.autInv_smul, smul_mul_assoc, mul_smul_comm, t.intertwine g b]⟩⟩

/-- Additive commutative group structure on `Intertwiner X Y`. -/
scoped instance instAddCommGroupIntertwiner : AddCommGroup (Intertwiner X Y) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Complex module structure on `Intertwiner X Y`. -/
scoped instance instModuleIntertwiner : Module ℂ (Intertwiner X Y) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

@[simp] theorem Intertwiner.zero_app (a : K) : (0 : Intertwiner X Y).app a = 0 := rfl
@[simp] theorem Intertwiner.add_app (t s : Intertwiner X Y) (a : K) :
    (t + s).app a = t.app a + s.app a := rfl
@[simp] theorem Intertwiner.neg_app (t : Intertwiner X Y) (a : K) :
    (-t).app a = -t.app a := rfl
@[simp] theorem Intertwiner.sub_app (t s : Intertwiner X Y) (a : K) :
    (t - s).app a = t.app a - s.app a := by
  rw [sub_eq_add_neg, Intertwiner.add_app, Intertwiner.neg_app, ← sub_eq_add_neg]
@[simp] theorem Intertwiner.smul_app (c : ℂ) (t : Intertwiner X Y) (a : K) :
    (c • t).app a = c • t.app a := rfl

@[simp]
theorem Intertwiner.sum_app {ι : Type*} (s : Finset ι) (f : ι → Intertwiner X Y) (a : K) :
    (∑ i ∈ s, f i).app a = ∑ i ∈ s, (f i).app a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Operator norm `‖t‖ := ‖t_{o₀}‖` at the basepoint `o₀`, independent of the choice of `o₀`. -/
noncomputable scoped instance instNormIntertwiner : Norm (Intertwiner X Y) where
  norm t := ‖t.app CausalPoset.nonempty.some‖

theorem Intertwiner.norm_def_at (t : Intertwiner X Y) (o : K) : ‖t‖ = ‖t.app o‖ :=
  t.norm_app_eq CausalPoset.nonempty.some o

theorem Intertwiner.normedSpaceCore (X Y : CovariantCocycle net) :
    NormedSpace.Core ℂ (Intertwiner X Y) where
  norm_nonneg t := norm_nonneg (t.app CausalPoset.nonempty.some)
  norm_smul c t := by
    simpa [Intertwiner.norm_def_at _ CausalPoset.nonempty.some] using norm_smul c _
  norm_triangle t s := by
    simpa [Intertwiner.norm_def_at _ CausalPoset.nonempty.some] using
      norm_add_le (t.app CausalPoset.nonempty.some) (s.app CausalPoset.nonempty.some)
  norm_eq_zero_iff t :=
    ⟨fun h => Intertwiner.ext_at CausalPoset.nonempty.some (norm_eq_zero.mp h),
     fun h => by subst h; simp [Intertwiner.norm_def_at _ CausalPoset.nonempty.some]⟩

/-- Normed additive commutative group structure on `Intertwiner X Y`. -/
noncomputable scoped instance instNormedAddCommGroupIntertwiner :
    NormedAddCommGroup (Intertwiner X Y) :=
  fast_instance% NormedAddCommGroup.ofCore (Intertwiner.normedSpaceCore X Y)

/-- Complex normed space structure on `Intertwiner X Y`. -/
noncomputable scoped instance instNormedSpaceIntertwiner :
    NormedSpace ℂ (Intertwiner X Y) :=
  fast_instance% NormedSpace.ofCore (Intertwiner.normedSpaceCore X Y)

noncomputable scoped instance instCompleteSpaceIntertwiner :
    CompleteSpace (Intertwiner X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF => ?_
  have hcauchy_at : ∀ a : K, CauchySeq (fun n => (F n).app a) := fun a =>
    Metric.cauchySeq_iff.mpr fun ε hε =>
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
      ⟨N, fun m hm n hn => by
        simpa only [dist_eq_norm, Intertwiner.norm_def_at (F m - F n) a, Intertwiner.sub_app]
          using hN m hm n hn⟩
  choose L hL using fun a => cauchySeq_tendsto_of_complete (hcauchy_at a)
  have hmem : ∀ a : K, L a ∈ net.alg a := fun a =>
    (net.alg a).isClosed.mem_of_tendsto (hL a)
      (Filter.Eventually.of_forall fun n => (F n).mem_alg a)
  have hinter : ∀ (g : P) (b : Simplex1 K),
      net.autInv g (L (g • b.d0)) * X.op g b = Y.op g b * L b.d1 := fun g b => by
    have hc : Continuous fun A : H →L[ℂ] H => net.autInv g A * X.op g b := by
      simp_rw [ObservableNet.autInv_def]; continuity
    exact tendsto_nhds_unique
      (((hc.tendsto _).comp (hL (g • b.d0))).congr fun n => (F n).intertwine g b)
      (((continuous_const.mul continuous_id).tendsto _).comp (hL b.d1))
  refine ⟨⟨L, hmem, hinter⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Intertwiner.norm_def_at _ CausalPoset.nonempty.some, Intertwiner.sub_app] using
    tendsto_iff_norm_sub_tendsto_zero.mp (hL CausalPoset.nonempty.some)

end AlgebraicAndBanach

namespace Intertwiner

section CompAndStar
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {W X Y Z : CovariantCocycle net}

/-- Identity intertwiner `(1_X)_a = 1_{\mathcal{H}}`. -/
def id (X : CovariantCocycle net) : Intertwiner X X where
  app _ := 1
  mem_alg _ := one_mem _
  intertwine _ _ := by simp

@[simp] theorem id_app (X : CovariantCocycle net) (a : K) : (id X).app a = 1 := rfl

/-- Composition of intertwiners `(s.comp t)_a = s_a * t_a` for `s ∈ (Y, Z)` and `t ∈ (X, Y)`. -/
def comp (s : Intertwiner Y Z) (t : Intertwiner X Y) : Intertwiner X Z where
  app a := s.app a * t.app a
  mem_alg a := mul_mem (s.mem_alg a) (t.mem_alg a)
  intertwine g b := by
    rw [ObservableNet.autInv_mul_op, mul_assoc, t.intertwine g b, ← mul_assoc,
      s.intertwine g b, mul_assoc]

@[simp] theorem comp_app (s : Intertwiner Y Z) (t : Intertwiner X Y) (a : K) :
    (s.comp t).app a = s.app a * t.app a := rfl
@[simp] theorem id_comp (t : Intertwiner X Y) : (id Y).comp t = t := by ext; simp
@[simp] theorem comp_id (t : Intertwiner X Y) : t.comp (id X) = t := by ext; simp
theorem comp_assoc (r : Intertwiner Y Z) (s : Intertwiner X Y) (t : Intertwiner W X) :
    (r.comp s).comp t = r.comp (s.comp t) := by ext; simp [mul_assoc]
@[simp] theorem zero_comp (t : Intertwiner X Y) : (0 : Intertwiner Y Z).comp t = 0 := by ext; simp
@[simp] theorem comp_zero (s : Intertwiner Y Z) : s.comp (0 : Intertwiner X Y) = 0 := by ext; simp
@[simp] theorem add_comp (s₁ s₂ : Intertwiner Y Z) (t : Intertwiner X Y) :
    (s₁ + s₂).comp t = s₁.comp t + s₂.comp t := by ext; simp [add_mul]
@[simp] theorem comp_add (s : Intertwiner Y Z) (t₁ t₂ : Intertwiner X Y) :
    s.comp (t₁ + t₂) = s.comp t₁ + s.comp t₂ := by ext; simp [mul_add]
@[simp] theorem neg_comp (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    (-s).comp t = -s.comp t := by ext; simp
@[simp] theorem comp_neg (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    s.comp (-t) = -s.comp t := by ext; simp
@[simp] theorem sub_comp (s₁ s₂ : Intertwiner Y Z) (t : Intertwiner X Y) :
    (s₁ - s₂).comp t = s₁.comp t - s₂.comp t := by ext; simp [sub_mul]
@[simp] theorem comp_sub (s : Intertwiner Y Z) (t₁ t₂ : Intertwiner X Y) :
    s.comp (t₁ - t₂) = s.comp t₁ - s.comp t₂ := by ext; simp [mul_sub]
@[simp] theorem smul_comp (c : ℂ) (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    (c • s).comp t = c • s.comp t := by ext; simp
@[simp] theorem comp_smul (c : ℂ) (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    s.comp (c • t) = c • s.comp t := by ext; simp

/-- Adjoint intertwiner `(t^*)_a = (t_a)^*` from `Y` to `X`. -/
noncomputable def star (t : Intertwiner X Y) : Intertwiner Y X where
  app a := Star.star (t.app a)
  mem_alg a := star_mem (t.mem_alg a)
  intertwine g b := by
    have h1 : Y.roberts (g • b.rev) * t.app (g • b.d0) = t.app (g • b.d1) * X.roberts (g • b.rev) :=
      (t.intertwine_roberts (g • b.rev)).symm
    have h2 : Star.star (Y.vertexOp b.d1 g) * net.autInv g (t.app (g • b.d1)) =
        t.app b.d1 * Star.star (X.vertexOp b.d1 g) := by
      have hdeg : net.autInv g (t.app (g • b.d1)) * X.vertexOp b.d1 g =
          Y.vertexOp b.d1 g * t.app b.d1 := t.intertwine g (Simplex1.degen b.d1)
      calc Star.star (Y.vertexOp b.d1 g) * net.autInv g (t.app (g • b.d1))
          = Star.star (Y.vertexOp b.d1 g) * ((net.autInv g (t.app (g • b.d1)) *
              X.vertexOp b.d1 g) * Star.star (X.vertexOp b.d1 g)) := by
              rw [mul_assoc (net.autInv _ _), X.vertexOp_mul_star, mul_one]
        _ = t.app b.d1 * Star.star (X.vertexOp b.d1 g) := by
              rw [hdeg, ← mul_assoc, ← mul_assoc, Y.star_vertexOp_mul, one_mul]
    have hstar : Star.star (Y.op g b) * net.autInv g (t.app (g • b.d0)) =
        t.app b.d1 * Star.star (X.op g b) := by
      calc Star.star (Y.op g b) * net.autInv g (t.app (g • b.d0))
          = Star.star (Y.vertexOp b.d1 g) *
              net.autInv g (Y.roberts (g • b.rev) * t.app (g • b.d0)) := by
              rw [Y.star_op_eq_star_vertexOp_mul g b, mul_assoc, ← ObservableNet.autInv_mul_op]
        _ = (Star.star (Y.vertexOp b.d1 g) * net.autInv g (t.app (g • b.d1))) *
              net.autInv g (X.roberts (g • b.rev)) := by
              rw [h1, ObservableNet.autInv_mul_op, mul_assoc]
        _ = t.app b.d1 * Star.star (X.op g b) := by
              rw [h2, mul_assoc, ← X.star_op_eq_star_vertexOp_mul g b]
    simpa [star_mul, ObservableNet.autInv_star] using congrArg Star.star hstar

@[simp] theorem star_app (t : Intertwiner X Y) (a : K) : t.star.app a = Star.star (t.app a) := rfl
@[simp] theorem star_id (X : CovariantCocycle net) : (id X).star = id X := by ext; simp
@[simp] theorem star_involutive (t : Intertwiner X Y) : t.star.star = t := by ext; simp
@[simp] theorem star_zero : (0 : Intertwiner X Y).star = 0 := by ext; simp
@[simp] theorem star_add (t s : Intertwiner X Y) : (t + s).star = t.star + s.star := by ext; simp
@[simp] theorem star_neg (t : Intertwiner X Y) : (-t).star = -t.star := by ext; simp
@[simp] theorem star_sub (t s : Intertwiner X Y) : (t - s).star = t.star - s.star := by ext; simp
@[simp] theorem star_smul (c : ℂ) (t : Intertwiner X Y) :
    (c • t).star = Star.star c • t.star := by ext; simp
@[simp] theorem star_comp (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    (s.comp t).star = t.star.comp s.star := by ext; simp

theorem norm_comp_le (s : Intertwiner Y Z) (t : Intertwiner X Y) : ‖s.comp t‖ ≤ ‖s‖ * ‖t‖ := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, comp_app]
  exact norm_mul_le _ _

@[simp] theorem norm_star (t : Intertwiner X Y) : ‖t.star‖ = ‖t‖ := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, star_app]
  exact _root_.norm_star _

theorem norm_star_comp_self (t : Intertwiner X Y) : ‖t.star.comp t‖ = ‖t‖ ^ 2 := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, comp_app, star_app, sq]
  exact CStarRing.norm_star_mul_self

end CompAndStar

end Intertwiner

section CategoryStructure
open CategoryTheory
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Banach $*$-category underlying `Z^1_c(\mathcal{A}_K)`. -/
noncomputable def covariantCocycleBanach (net : ObservableNet K P H) :
    BanachStarCategory.{max uK uP uH, max uK uH} where
  Obj := CovariantCocycle net
  Hom := Intertwiner
  instNormedAddCommGroup _ _ := instNormedAddCommGroupIntertwiner
  instNormedSpace _ _ := instNormedSpaceIntertwiner
  instCompleteSpace _ _ := instCompleteSpaceIntertwiner
  comp := Intertwiner.comp
  comp_assoc := Intertwiner.comp_assoc
  add_comp := Intertwiner.add_comp
  comp_add := Intertwiner.comp_add
  smul_comp := Intertwiner.smul_comp
  comp_smul := Intertwiner.comp_smul
  norm_comp_le := Intertwiner.norm_comp_le
  starHom := Intertwiner.star
  starHom_involutive := Intertwiner.star_involutive
  starHom_add := Intertwiner.star_add
  starHom_smul := Intertwiner.star_smul
  starHom_comp := Intertwiner.star_comp

/-- The unital $C^*$-category `Z^1_c(\mathcal{A}_K)` of covariant 1-cocycles and intertwiners. -/
noncomputable def covariantCocycleCStarCategory (net : ObservableNet K P H) :
    CStarCategory.{max uK uP uH, max uK uH} :=
  CStarCategory.ofSpectrumNonneg (covariantCocycleBanach net)
    (fun t => Intertwiner.norm_star_comp_self t)
    (fun {X _} t => by
      intro _ _ z hz
      let B := covariantCocycleBanach net
      let _ : PartialOrder (B.Hom X X) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (B.Hom X X) := CStarAlgebra.spectralOrderedRing _
      let o : K := CausalPoset.nonempty.some
      let ev : B.Hom X X →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
        { toFun := fun s => s.app o
          map_zero' := Intertwiner.zero_app o
          map_add' := fun s₁ s₂ => Intertwiner.add_app s₁ s₂ o
          map_smul' := fun c s => Intertwiner.smul_app c s o
          map_mul' := fun s₁ s₂ => Intertwiner.comp_app s₁ s₂ o
          map_star' := fun s => Intertwiner.star_app s o }
      have hinj : Function.Injective ev := fun _ _ h => Intertwiner.ext_at o h
      let ss : B.Hom X X := B.comp (B.starHom t) t
      have hpos : 0 ≤ ss := (NonUnitalStarAlgHom.map_le_map_iff ev hinj).mp
        (by rw [map_zero]; exact star_mul_self_nonneg (t.app o))
      have hpos_u : 0 ≤ (ss : Unitization ℂ (B.Hom X X)) := Unitization.inr_nonneg_iff.mpr hpos
      have hre : z = (z.re : ℂ) := (IsSelfAdjoint.of_nonneg hpos_u).mem_spectrum_eq_re hz
      exact ⟨z.re, spectrum_nonneg_of_nonneg hpos_u (by
        rw [← spectrum.algebraMap_mem_iff ℂ]; exact hre ▸ hz), hre.symm⟩)

@[simp] theorem covariantCocycleCStarCategory_obj (net : ObservableNet K P H) :
    (covariantCocycleCStarCategory net).Obj = CovariantCocycle net := rfl

@[simp] theorem covariantCocycleCStarCategory_hom (net : ObservableNet K P H)
    (X Y : CovariantCocycle net) :
    (covariantCocycleCStarCategory net).Hom X Y = Intertwiner X Y := rfl

@[simp] theorem covariantCocycleCStarCategory_comp (net : ObservableNet K P H)
    {X Y Z : CovariantCocycle net} (s : Intertwiner Y Z) (t : Intertwiner X Y) :
    (covariantCocycleCStarCategory net).comp s t = s.comp t := rfl

@[simp] theorem covariantCocycleCStarCategory_starHom (net : ObservableNet K P H)
    {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    (covariantCocycleCStarCategory net).starHom t = t.star := rfl

/-- Canonical `HasIdentities` instance on `covariantCocycleCStarCategory net`. -/
scoped instance instHasIdentitiesCovariantCocycle (net : ObservableNet K P H) :
    (covariantCocycleCStarCategory net).HasIdentities where
  idObj := Intertwiner.id
  idObj_comp := Intertwiner.id_comp
  comp_idObj := Intertwiner.comp_id

@[simp] theorem covariantCocycleCStarCategory_idObj (net : ObservableNet K P H)
    (X : CovariantCocycle net) :
    (covariantCocycleCStarCategory net).idObj X = Intertwiner.id X := rfl

theorem isStarProjection_intertwiner_iff {net : ObservableNet K P H}
    {X : CovariantCocycle net} (e : Intertwiner X X) :
    (covariantCocycleCStarCategory net).IsStarProjection e ↔ e.comp e = e ∧ e.star = e :=
  (covariantCocycleCStarCategory net).isStarProjection_iff e

theorem isStarProjection_intertwiner_app {net : ObservableNet K P H}
    {X : CovariantCocycle net} {e : Intertwiner X X}
    (he : (covariantCocycleCStarCategory net).IsStarProjection e) (a : K) :
    IsStarProjection (e.app a) := by
  rw [isStarProjection_intertwiner_iff] at he
  exact ⟨by change e.app a * e.app a = e.app a; exact congrArg (fun t => t.app a) he.1,
    by change Star.star (e.app a) = e.app a; exact congrArg (fun t => t.app a) he.2⟩

theorem isIsometry_intertwiner_iff {net : ObservableNet K P H}
    {X Y : CovariantCocycle net} (w : Intertwiner X Y) :
    (covariantCocycleCStarCategory net).IsIsometry w ↔ w.star.comp w = Intertwiner.id X :=
  (covariantCocycleCStarCategory net).isIsometry_iff w

theorem isUnitary_intertwiner_iff {net : ObservableNet K P H}
    {X Y : CovariantCocycle net} (u : Intertwiner X Y) :
    (covariantCocycleCStarCategory net).IsUnitary u ↔
      u.star.comp u = Intertwiner.id X ∧ u.comp u.star = Intertwiner.id Y :=
  (covariantCocycleCStarCategory net).isUnitary_iff u

/-- Mathlib `CategoryTheory.Category` instance on `CovariantCocycle net`, with categorical
composition `(f ≫ g).app a = g.app a * f.app a`. -/
scoped instance instCategoryCovariantCocycle (net : ObservableNet K P H) :
    CategoryTheory.Category.{max uK uH, max uK uP uH} (CovariantCocycle net) where
  Hom X Y := Intertwiner X Y
  id X := Intertwiner.id X
  comp f g := g.comp f
  id_comp f := Intertwiner.comp_id f
  comp_id f := Intertwiner.id_comp f
  assoc f g h := (Intertwiner.comp_assoc h g f).symm

theorem category_hom_def {net : ObservableNet K P H} (X Y : CovariantCocycle net) :
    (X ⟶ Y) = Intertwiner X Y := rfl

@[simp] theorem category_id_app {net : ObservableNet K P H} (X : CovariantCocycle net) (a : K) :
    ((𝟙 X : Intertwiner X X)).app a = 1 := rfl

@[simp] theorem category_comp_app {net : ObservableNet K P H} {X Y Z : CovariantCocycle net}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : K) :
    (f ≫ g).app a = g.app a * f.app a := rfl

end CategoryStructure

/-! ### Identity cocycle, irreducibility, subobjects, and direct sums -/

section UnitCocycleAndClosure
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trivial (identity) covariant 1-cocycle `I_b(g) = 1_{\mathcal{H}}`. -/
def unitCocycle (net : ObservableNet K P H) : CovariantCocycle net where
  op _ _ := 1
  op_mem_alg _ _ := one_mem _
  star_op_mul_op _ _ := by simp
  op_mul_star_op _ _ := by simp
  cocycle_eq _ _ _ := by simp

@[simp] theorem unitCocycle_op (net : ObservableNet K P H) (g : P) (b : Simplex1 K) :
    (unitCocycle net).op g b = 1 := rfl
@[simp] theorem unitCocycle_roberts (net : ObservableNet K P H) (b : Simplex1 K) :
    (unitCocycle net).roberts b = 1 := rfl
@[simp] theorem unitCocycle_evalPath (net : ObservableNet K P H) {a o : K}
    (p : CausalPath K a o) : (unitCocycle net).evalPath p = 1 := by
  induction p with | single _ => rfl | step _ _ ih => simp [ih]
@[simp] theorem unitCocycle_transporter (net : ObservableNet K P H) (a o : K) :
    (unitCocycle net).transporter a o = 1 := by
  rw [← (unitCocycle net).evalPath_eq_transporter (CausalPoset.k6_total a o).some,
    unitCocycle_evalPath]
@[simp] theorem unitCocycle_vertexOp (net : ObservableNet K P H) (o : K) (g : P) :
    (unitCocycle net).vertexOp o g = 1 := rfl

/-- An object `X` of `Z^1_c(\mathcal{A}_K)` is irreducible if `(X, X) = \mathbb{C} \cdot 1_X`. -/
def CovariantCocycle.IsIrreducible {net : ObservableNet K P H} (X : CovariantCocycle net) : Prop :=
  ∀ t : Intertwiner X X, ∃ c : ℂ, t = c • Intertwiner.id X

theorem CovariantCocycle.isIrreducible_def {net : ObservableNet K P H}
    (X : CovariantCocycle net) :
    X.IsIrreducible = (∀ t : Intertwiner X X, ∃ c : ℂ, t = c • Intertwiner.id X) := rfl

@[simp] theorem CovariantCocycle.isIrreducible_iff {net : ObservableNet K P H}
    (X : CovariantCocycle net) :
    X.IsIrreducible ↔ ∀ t : Intertwiner X X, ∃ c : ℂ, t = c • Intertwiner.id X := Iff.rfl

/-- By path connectedness (**K6**), causality, and factoriality, the identity cocycle
`unitCocycle net` is irreducible. -/
theorem isIrreducible_unitCocycle (net : ObservableNet K P H) :
    (unitCocycle net).IsIrreducible := by
  intro t
  let o : K := CausalPoset.nonempty.some
  have hconst : ∀ a : K, t.app a = t.app o := fun a => by
    obtain ⟨p⟩ := CausalPoset.k6_total o a
    simpa only [unitCocycle_evalPath, one_mul, star_one, mul_one] using t.app_eq_conj_evalPath p
  obtain ⟨c, hc⟩ := net.eq_smul_one_of_forall_mem_alg fun a => hconst a ▸ t.mem_alg a
  exact ⟨c, Intertwiner.ext (funext fun a => by simp [hconst a, hc])⟩

/-- Any covariant 1-cocycle unitarily isomorphic to an irreducible cocycle is irreducible. -/
theorem isIrreducible_of_unitaryIso {net : ObservableNet K P H} {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) (hX : X.IsIrreducible) :
    Y.IsIrreducible := by
  intro t
  let uh : Intertwiner X Y := u.hom
  obtain ⟨c, hc⟩ := hX (uh.star.comp (t.comp uh))
  have hu2 : uh.comp uh.star = Intertwiner.id Y := u.hom_comp_starHom
  refine ⟨c, ?_⟩
  calc t = (uh.comp uh.star).comp (t.comp (uh.comp uh.star)) := by
        rw [hu2, Intertwiner.id_comp, Intertwiner.comp_id]
    _ = uh.comp ((uh.star.comp (t.comp uh)).comp uh.star) := by simp only [Intertwiner.comp_assoc]
    _ = uh.comp ((c • Intertwiner.id X).comp uh.star) := by rw [hc]
    _ = c • Intertwiner.id Y := by
        rw [Intertwiner.smul_comp, Intertwiner.id_comp, Intertwiner.comp_smul, hu2]

/-- **Proposition (Subobject closure, §3.2)**: every nonzero `*`-projection `e ∈ (X, X)` splits
via an isometric intertwiner `w ∈ (Y, X)` with `w^* w = 1_Y` and `w w^* = e`. -/
theorem exists_subobject_of_isStarProjection {net : ObservableNet K P H}
    {X : CovariantCocycle net} (e : Intertwiner X X)
    (he : (covariantCocycleCStarCategory net).IsStarProjection e) (hne : e ≠ 0) :
    ∃ (Y : CovariantCocycle net) (w : Intertwiner Y X),
      w.star.comp w = Intertwiner.id Y ∧ w.comp w.star = e := by
  have he_app : ∀ a : K, e.app a ≠ 0 := fun a h =>
    hne (Intertwiner.ext_at a (h.trans (Intertwiner.zero_app a).symm))
  have hk_choice : ∀ a : K, ∃ (b : Simplex1 K) (v : H →L[ℂ] H),
      b.d0 = a ∧ b.supp = a ∧ v ∈ net.alg a ∧ star v * v = 1 ∧ v * star v = e.app b.d1 := by
    intro a
    obtain ⟨k_a, _, hk_a, _⟩ := CausalPoset.k1 a
    obtain ⟨v, hva, hvv, hve⟩ := net.borchers hk_a (e.app k_a) (e.mem_alg k_a)
      (isStarProjection_intertwiner_app he k_a) (he_app k_a)
    exact ⟨⟨a, k_a, a, le_rfl, CausalPoset.strictRel_le hk_a⟩, v, rfl, rfl, hva, hvv, hve⟩
  choose b v hbd0 hbsupp hv_mem hv_iso hv_proj using hk_choice
  let w : K → (H →L[ℂ] H) := fun a => X.roberts (b a) * v a
  have hw_mem : ∀ a : K, w a ∈ net.alg a := fun a =>
    mul_mem (by simpa only [hbsupp a] using X.roberts_mem_alg (b a)) (hv_mem a)
  have hw_iso : ∀ a : K, star (w a) * w a = 1 := fun a => by
    simp only [w, star_mul, mul_assoc]
    rw [← mul_assoc (star (X.roberts (b a))), X.star_roberts_mul_self, one_mul, hv_iso a]
  have hw_proj : ∀ a : K, w a * star (w a) = e.app a := fun a => by
    have he_b : e.app a * X.roberts (b a) = X.roberts (b a) * e.app (b a).d1 := by
      simpa only [hbd0 a] using e.intertwine_roberts (b a)
    simp only [w, star_mul, mul_assoc]
    rw [← mul_assoc (v a), hv_proj a, ← mul_assoc (X.roberts (b a)), ← he_b, mul_assoc,
      X.roberts_mul_star_self, mul_one]
  let Yop : P → Simplex1 K → (H →L[ℂ] H) := fun g s =>
    net.autInv g (star (w (g • s.d0))) * X.op g s * w s.d1
  have hY_mem : ∀ (g : P) (s : Simplex1 K), Yop g s ∈ net.alg s.supp := fun g s =>
    mul_mem (mul_mem (net.isotony s.d0_le (net.autInv_mem_alg (star_mem (hw_mem (g • s.d0)))))
      (X.op_mem_alg g s)) (net.isotony s.d1_le (hw_mem s.d1))
  have hY_star_mul : ∀ (g : P) (s : Simplex1 K), star (Yop g s) * Yop g s = 1 := fun g s => by
    simp only [Yop, star_mul, star_star, ObservableNet.autInv_star, mul_assoc]
    rw [← mul_assoc (net.autInv g (w _)), ← ObservableNet.autInv_star,
      ← ObservableNet.autInv_mul_op, hw_proj (g • s.d0), ← mul_assoc (net.autInv g _),
      e.intertwine g s, ← mul_assoc (star (X.op g s)), ← mul_assoc (star (X.op g s)),
      X.star_op_mul_op, one_mul, ← hw_proj s.d1, mul_assoc (w s.d1), hw_iso s.d1, mul_one,
      hw_iso s.d1]
  have hY_mul_star : ∀ (g : P) (s : Simplex1 K), Yop g s * star (Yop g s) = 1 := fun g s => by
    simp only [Yop, star_mul, star_star, ObservableNet.autInv_star, mul_assoc]
    rw [← mul_assoc (w s.d1), hw_proj s.d1, ← mul_assoc (X.op g s), ← e.intertwine g s,
      mul_assoc (net.autInv g (e.app _)), ← mul_assoc (X.op g s), X.op_mul_star_op, one_mul,
      ← ObservableNet.autInv_mul_op, ← hw_proj (g • s.d0), mul_assoc (w _), hw_iso (g • s.d0),
      mul_one, ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op, hw_iso (g • s.d0),
      ObservableNet.autInv_one_op]
  have hY_cocycle : ∀ (c : Simplex2 K) (σ g : P),
      Yop (σ * g) c.d1 = net.autInv g (Yop σ (g • c.d0)) * Yop g c.d2 := fun c σ g => by
    have hint := e.intertwine σ (g • c.d0)
    simp only [Simplex1.smul_d0, Simplex1.smul_d1, c.d1_d0] at hint
    symm
    simp only [Yop, Simplex1.smul_d0, Simplex1.smul_d1, ObservableNet.autInv_mul_op,
      ← ObservableNet.autInv_mul, c.d1_d0, mul_assoc]
    rw [← mul_assoc (net.autInv g (w _)), ← ObservableNet.autInv_mul_op, hw_proj,
      ← mul_assoc (net.autInv g (X.op _ _)), ← ObservableNet.autInv_mul_op, ← hint,
      ObservableNet.autInv_mul_op, ← ObservableNet.autInv_mul]
    rw [← mul_assoc (net.autInv (σ * g) (star (w _))),
      ← mul_assoc (net.autInv (σ * g) (star (w _))), ← ObservableNet.autInv_mul_op, ← hw_proj,
      ← mul_assoc (star (w _)), hw_iso, one_mul, c.d0_d0, mul_smul,
      mul_assoc (net.autInv (σ * g) (star (w _))), ← mul_assoc (net.autInv g (X.op _ _)),
      ← X.cocycle_eq c σ g, c.d1_d1]
  let Y : CovariantCocycle net := ⟨Yop, hY_mem, hY_star_mul, hY_mul_star, hY_cocycle⟩
  let wInt : Intertwiner Y X :=
    { app := w, mem_alg := hw_mem
      intertwine := fun g s => by
        change net.autInv g (w (g • s.d0)) *
          (net.autInv g (star (w (g • s.d0))) * X.op g s * w s.d1) = X.op g s * w s.d1
        rw [← mul_assoc (net.autInv g (w _)), ← mul_assoc (net.autInv g (w _)),
          ← ObservableNet.autInv_mul_op, hw_proj (g • s.d0), mul_assoc (net.autInv g _),
          ← mul_assoc (net.autInv g _) (X.op g s), e.intertwine g s, mul_assoc (X.op g s),
          ← hw_proj s.d1, mul_assoc (w s.d1), hw_iso s.d1, mul_one] }
  exact ⟨Y, wInt, Intertwiner.ext (funext hw_iso), Intertwiner.ext (funext hw_proj)⟩

/-- Every nonzero `*`-projection in `covariantCocycleCStarCategory net` splits in the sense of
`CStarCategory.SplitsProjection`. -/
theorem splitsProjection_of_isStarProjection {net : ObservableNet K P H}
    {X : CovariantCocycle net} {e : Intertwiner X X}
    (he : (covariantCocycleCStarCategory net).IsStarProjection e) (hne : e ≠ 0) :
    (covariantCocycleCStarCategory net).SplitsProjection e := by
  obtain ⟨Y, w, hw_iso, hw_proj⟩ := exists_subobject_of_isStarProjection e he hne
  exact ⟨Y, w, hw_iso, hw_proj⟩

/-- **Proposition (Direct sum closure, §3.2)**: under `HasNonTrivialLocalAlgebras net`, any pair
`(X, Y)` admits a direct sum `Z` with isometric intertwiners `w ∈ (X, Z)` and `v ∈ (Y, Z)` such
that `w^* w = 1_X`, `v^* v = 1_Y`, and `w w^* + v v^* = 1_Z`. -/
theorem exists_directSum_of_hasNonTrivialLocalAlgebras {net : ObservableNet K P H}
    (hnt : net.HasNonTrivialLocalAlgebras) (X Y : CovariantCocycle net) :
    ∃ (Z : CovariantCocycle net) (w : Intertwiner X Z) (v : Intertwiner Y Z),
      w.star.comp w = Intertwiner.id X ∧ v.star.comp v = Intertwiner.id Y ∧
        w.comp w.star + v.comp v.star = Intertwiner.id Z := by
  have hcuntz : ∀ a : K, ∃ w v : H →L[ℂ] H,
      w ∈ net.alg a ∧ v ∈ net.alg a ∧
      star w * w = 1 ∧ star v * v = 1 ∧ w * star w + v * star v = 1 ∧
      star w * v = 0 ∧ star v * w = 0 := fun a => by
    obtain ⟨w, hw, v, hv, hrest⟩ := net.exists_cuntz_pair_of_borchers hnt a
    exact ⟨w, v, hw, hv, hrest⟩
  choose w v hwm hvm hww hvv hsum hwv hvw using hcuntz
  let term (u : K → H →L[ℂ] H) (A : CovariantCocycle net) (g : P) (s : Simplex1 K) :
      H →L[ℂ] H :=
    net.autInv g (u (g • s.d0)) * A.op g s * star (u s.d1)
  have h_smul_self : ∀ (u : K → H →L[ℂ] H) (A : CovariantCocycle net) (g : P) (s : Simplex1 K),
      (∀ a, star (u a) * u a = 1) → star (term u A g s) * term u A g s = u s.d1 * star (u s.d1) :=
    fun u A g s hu => by
    simp only [term, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (net.autInv g (u _))) (net.autInv g (u _)),
      ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op, hu, ObservableNet.autInv_one_op,
      one_mul, ← mul_assoc (star (A.op g s)), A.star_op_mul_op, one_mul]
  have h_smul_orth : ∀ (u₁ u₂ : K → H →L[ℂ] H) (A₁ A₂ : CovariantCocycle net) (g : P)
      (s : Simplex1 K), (∀ a, star (u₁ a) * u₂ a = 0) →
      star (term u₁ A₁ g s) * term u₂ A₂ g s = 0 := fun u₁ u₂ A₁ A₂ g s hu => by
    simp only [term, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (net.autInv g (u₁ _))) (net.autInv g (u₂ _)),
      ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op, hu, ObservableNet.autInv_zero,
      zero_mul, mul_zero, mul_zero]
  have h_muls_self : ∀ (u : K → H →L[ℂ] H) (A : CovariantCocycle net) (g : P) (s : Simplex1 K),
      (∀ a, star (u a) * u a = 1) →
      term u A g s * star (term u A g s) = net.autInv g (u (g • s.d0) * star (u (g • s.d0))) :=
    fun u A g s hu => by
    simp only [term, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (u s.d1)) (u s.d1), hu s.d1, one_mul, ← mul_assoc (A.op g s),
      A.op_mul_star_op, one_mul, ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op]
  have h_muls_orth : ∀ (u₁ u₂ : K → H →L[ℂ] H) (A₁ A₂ : CovariantCocycle net) (g : P)
      (s : Simplex1 K), (∀ a, star (u₁ a) * u₂ a = 0) →
      term u₁ A₁ g s * star (term u₂ A₂ g s) = 0 := fun u₁ u₂ A₁ A₂ g s hu => by
    simp only [term, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (u₁ s.d1)) (u₂ s.d1), hu s.d1, zero_mul, mul_zero, mul_zero]
  have h_coc_self : ∀ (u : K → H →L[ℂ] H) (A : CovariantCocycle net) (c : Simplex2 K)
      (σ g : P), (∀ a, star (u a) * u a = 1) →
      net.autInv g (term u A σ (g • c.d0)) * term u A g c.d2 = term u A (σ * g) c.d1 :=
    fun u A c σ g hu => by
    simp only [term, Simplex1.smul_d0, Simplex1.smul_d1, ObservableNet.autInv_mul_op,
      ObservableNet.autInv_star, ← ObservableNet.autInv_mul, c.d0_d0, c.d1_d0, mul_smul, mul_assoc]
    rw [← mul_assoc (star (net.autInv g (u _))) (net.autInv g (u _)),
      ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op, hu, ObservableNet.autInv_one_op,
      one_mul, ← mul_assoc (net.autInv g (A.op _ _)), ← A.cocycle_eq c σ g, c.d1_d1]
  have h_coc_orth : ∀ (u₁ u₂ : K → H →L[ℂ] H) (A₁ A₂ : CovariantCocycle net) (c : Simplex2 K)
      (σ g : P), (∀ a, star (u₁ a) * u₂ a = 0) →
      net.autInv g (term u₁ A₁ σ (g • c.d0)) * term u₂ A₂ g c.d2 = 0 :=
    fun u₁ u₂ A₁ A₂ c σ g hu => by
    simp only [term, Simplex1.smul_d0, Simplex1.smul_d1, ObservableNet.autInv_mul_op,
      ObservableNet.autInv_star, ← ObservableNet.autInv_mul, c.d1_d0, mul_assoc]
    rw [← mul_assoc (star (net.autInv g (u₁ _))) (net.autInv g (u₂ _)),
      ← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op, hu, ObservableNet.autInv_zero,
      zero_mul, mul_zero, mul_zero]
  let Zop : P → Simplex1 K → (H →L[ℂ] H) := fun g s => term w X g s + term v Y g s
  have hZ_mem : ∀ (g : P) (s : Simplex1 K), Zop g s ∈ net.alg s.supp := fun g s =>
    add_mem
      (mul_mem (mul_mem (net.isotony s.d0_le (net.autInv_mem_alg (hwm (g • s.d0))))
        (X.op_mem_alg g s)) (net.isotony s.d1_le (star_mem (hwm s.d1))))
      (mul_mem (mul_mem (net.isotony s.d0_le (net.autInv_mem_alg (hvm (g • s.d0))))
        (Y.op_mem_alg g s)) (net.isotony s.d1_le (star_mem (hvm s.d1))))
  have hZ_star_mul : ∀ (g : P) (s : Simplex1 K), star (Zop g s) * Zop g s = 1 := fun g s => by
    dsimp only [Zop]
    rw [star_add, add_mul, mul_add, mul_add, h_smul_self w X g s hww,
      h_smul_orth w v X Y g s hwv, h_smul_orth v w Y X g s hvw, h_smul_self v Y g s hvv,
      add_zero, zero_add, hsum s.d1]
  have hZ_mul_star : ∀ (g : P) (s : Simplex1 K), Zop g s * star (Zop g s) = 1 := fun g s => by
    dsimp only [Zop]
    rw [star_add, add_mul, mul_add, mul_add, h_muls_self w X g s hww,
      h_muls_orth w v X Y g s hwv, h_muls_orth v w Y X g s hvw, h_muls_self v Y g s hvv,
      add_zero, zero_add, ← ObservableNet.autInv_add, hsum (g • s.d0),
      ObservableNet.autInv_one_op]
  have hZ_cocycle : ∀ (c : Simplex2 K) (σ g : P),
      Zop (σ * g) c.d1 = net.autInv g (Zop σ (g • c.d0)) * Zop g c.d2 := fun c σ g => by
    symm; dsimp only [Zop]
    rw [ObservableNet.autInv_add, add_mul, mul_add, mul_add, h_coc_self w X c σ g hww,
      h_coc_orth w v X Y c σ g hwv, h_coc_orth v w Y X c σ g hvw, h_coc_self v Y c σ g hvv,
      add_zero, zero_add]
  let Z : CovariantCocycle net := ⟨Zop, hZ_mem, hZ_star_mul, hZ_mul_star, hZ_cocycle⟩
  let wInt : Intertwiner X Z :=
    { app := w, mem_alg := hwm
      intertwine := fun g s => by
        change _ = (term w X g s + term v Y g s) * w s.d1
        dsimp only [term]
        rw [add_mul, mul_assoc _ (star (w s.d1)), hww s.d1, mul_one,
          mul_assoc _ (star (v s.d1)), hvw s.d1, mul_zero, add_zero] }
  let vInt : Intertwiner Y Z :=
    { app := v, mem_alg := hvm
      intertwine := fun g s => by
        change _ = (term w X g s + term v Y g s) * v s.d1
        dsimp only [term]
        rw [add_mul, mul_assoc _ (star (w s.d1)), hwv s.d1, mul_zero, zero_add,
          mul_assoc _ (star (v s.d1)), hvv s.d1, mul_one] }
  exact ⟨Z, wInt, vInt, Intertwiner.ext (funext hww), Intertwiner.ext (funext hvv),
    Intertwiner.ext (funext hsum)⟩

/-- Binary direct-sum inclusion map `[X, Y].get i → Z` for `covariantCocycleCStarCategory net`. -/
def binaryDirectSumIncl {net : ObservableNet K P H} {X Y Z : CovariantCocycle net}
    (w : Intertwiner X Z) (v : Intertwiner Y Z) :
    ∀ i : Fin ([X, Y] : List (CovariantCocycle net)).length,
      (covariantCocycleCStarCategory net).Hom ([X, Y].get i) Z
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => v
  | ⟨_ + 2, h⟩ => absurd h (by dsimp; omega)

@[simp] theorem binaryDirectSumIncl_zero {net : ObservableNet K P H} {X Y Z : CovariantCocycle net}
    (w : Intertwiner X Z) (v : Intertwiner Y Z) : binaryDirectSumIncl w v 0 = w := rfl

@[simp] theorem binaryDirectSumIncl_one {net : ObservableNet K P H} {X Y Z : CovariantCocycle net}
    (w : Intertwiner X Z) (v : Intertwiner Y Z) : binaryDirectSumIncl w v 1 = v := rfl

private theorem isDirectSum_two_iff {B : CStarCategory} [B.HasIdentities]
    (x y z : B.Obj) (ι : ∀ i : Fin ([x, y] : List B.Obj).length, B.Hom ([x, y].get i) z) :
    B.IsDirectSum [x, y] z ι ↔
      B.IsIsometry (ι 0) ∧ B.IsIsometry (ι 1) ∧
        B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) = B.idObj z := by
  have h2 : (∑ i : Fin ([x, y] : List B.Obj).length, B.comp (ι i) (B.starHom (ι i))) =
      B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) :=
    Fin.sum_univ_two _
  rw [CStarCategory.isDirectSum_iff, h2]
  exact ⟨fun ⟨hi, hs⟩ => ⟨hi 0, hi 1, hs⟩,
    fun ⟨h0, h1, hs⟩ => ⟨fun i => by fin_cases i <;> assumption, hs⟩⟩

/-- Any pair of isometries `(w, v)` with `w w^* + v v^* = 1_Z` witnesses a
`CStarCategory.IsDirectSum` of `[X, Y]` in `covariantCocycleCStarCategory net`. -/
theorem binaryDirectSumIncl_isDirectSum {net : ObservableNet K P H} {X Y Z : CovariantCocycle net}
    {w : Intertwiner X Z} {v : Intertwiner Y Z}
    (hw : w.star.comp w = Intertwiner.id X) (hv : v.star.comp v = Intertwiner.id Y)
    (hsum : w.comp w.star + v.comp v.star = Intertwiner.id Z) :
    (covariantCocycleCStarCategory net).IsDirectSum [X, Y] Z (binaryDirectSumIncl w v) := by
  rw [isDirectSum_two_iff (B := covariantCocycleCStarCategory net) X Y Z (binaryDirectSumIncl w v)]
  exact ⟨hw, hv, hsum⟩

/-- Direct-sum closure of `covariantCocycleCStarCategory net` expressed via
`CStarCategory.IsDirectSum`. -/
theorem isDirectSum_of_hasNonTrivialLocalAlgebras {net : ObservableNet K P H}
    (hnt : net.HasNonTrivialLocalAlgebras) (X Y : CovariantCocycle net) :
    ∃ (Z : CovariantCocycle net) (w : Intertwiner X Z) (v : Intertwiner Y Z),
      (covariantCocycleCStarCategory net).IsDirectSum [X, Y] Z (binaryDirectSumIncl w v) := by
  obtain ⟨Z, w, v, hw, hv, hsum⟩ := exists_directSum_of_hasNonTrivialLocalAlgebras hnt X Y
  exact ⟨Z, w, v, binaryDirectSumIncl_isDirectSum hw hv hsum⟩

end UnitCocycleAndClosure

end Papers.arxiv_2306_08449
