module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v5, https://arxiv.org/abs/2305.04173v5.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Papers.arxiv_2305_04173.TruncatedSeries
public import Papers.arxiv_2305_04173.Cohomology2
public import Papers.arxiv_2305_04173.ThirdCohomologyDefs

/-!
# Third Yang–Baxter Hochschild Cohomology and Hochschild Obstructions

This module formalizes the degree-4 cochain spaces, bundled degree-3 differentials, cochain-complex
identities, third cohomology groups, and Hochschild quadratic and higher-order obstruction theory
from Sections 6.1–6.2 and Appendix A of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v5`), under standard Lean axioms:

1. **Degree-4 cochain spaces and degree-3 differentials** (Section 6.1): `C4H`, `C4YB`,
   `YIFourCochain`, `IYFourCochain`, `YBHFourCochain` (`C4YBH`), and bundled $k$-linear
   differentials `d3YI`, `d3IY`, and `d3YBH`.
2. **Deformation tensor-power bridge**: `deformT1Equiv`–`deformT4Equiv`, `deformBaseChange`,
   `deformMapCoeff`, leg-compatibility identities over `TruncSeries k m`, formal sum evaluators
   `deformMulSum` and `deformYBSum`, and coefficient formulas for `ybDefect`, `yiDefect`,
   `iyDefect`, and `assocDefect`.
3. **Proposition 6.1 and third cohomology groups** (Section 6.1): `d3H_comp_d2H`, `d3YB_comp_d2YB`,
   `d3YI_comp_d2YBH`, `d3IY_comp_d2YBH`, `d3YBH_comp_d2YBH`, `BraidedAlgebra.d3YBH_comp_d2YBH`,
   and the third cohomology modules `HochschildH3`, `YBH3`, and `H3YBH`.
4. **Hochschild quadratic and higher-order obstructions** (Section 6.2 & Appendix A): `theta2H`,
   Lemma 6.2 (`isAssociativeMul_quadDeform_iff`), Lemma 6.3 (`d3H_theta2H`), vanishing-$H^3$
   integrability (`exists_quadHochschild_of_subsingleton_H3`), and higher-order Hochschild
   obstructions (`thetaH`, `isAssociativeMul_higherDeform_iff`, `d3H_thetaH`,
   `exists_higherHochschild_of_subsingleton_H3`).

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 6.1, Proposition 6.1: `YIFourCochain`, `IYFourCochain`,
  `YBHFourCochain`, `C4YBH`, `d3YI`, `d3IY`, `d3YBH`, `d3YI_comp_d2YBH`, `d3IY_comp_d2YBH`,
  `d3YBH_comp_d2YBH`, `H3YBH`
- `YBHoch_arXiv_v3.tex`, Section 6.2 & Appendix A, Lemmas 6.2–6.3: `theta2H`,
  `isAssociativeMul_quadDeform_iff`, `d3H_theta2H`,
  `exists_quadHochschild_of_subsingleton_H3`, `thetaH`, `isAssociativeMul_higherDeform_iff`,
  `d3H_thetaH`

## Formalization Notes

See `ThirdCohomologyDefs` for the corrected tensor-leg identities and signs in the mixed degree-3
differentials $\delta^{3,i}_{\mathrm{YI}}$ and $\delta^{3,i}_{\mathrm{IY}}$ ($i = 1, 2, 3$).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section FourCochainSpaces

/-- Hochschild $4$-cochain space $C^4_{\mathrm{H}}(V, V) = \mathrm{Hom}_k(V^{\otimes 4}, V)$. -/
abbrev C4H (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] := T4 k V →ₗ[k] V

/-- Yang–Baxter $4$-cochain space
$C^4_{\mathrm{YB}}(V, V) = \mathrm{Hom}_k(V^{\otimes 4}, V^{\otimes 4})$. -/
abbrev C4YB (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] := T4 k V →ₗ[k] T4 k V

/-- Mixed $\mathrm{YI}$ $4$-cochain space receiving $\delta^{3,1}_{\mathrm{YI}}$,
$\delta^{3,2}_{\mathrm{YI}}$, and $\delta^{3,3}_{\mathrm{YI}}$. -/
@[ext] structure YIFourCochain (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- First mixed $\mathrm{YI}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 3}$. -/
  yi1 : T4 k V →ₗ[k] T3 k V
  /-- Second mixed $\mathrm{YI}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 2}$. -/
  yi2 : T4 k V →ₗ[k] T2 k V
  /-- Third mixed $\mathrm{YI}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 2}$. -/
  yi3 : T4 k V →ₗ[k] T2 k V

/-- Mixed $\mathrm{IY}$ $4$-cochain space receiving $\delta^{3,1}_{\mathrm{IY}}$,
$\delta^{3,2}_{\mathrm{IY}}$, and $\delta^{3,3}_{\mathrm{IY}}$. -/
@[ext] structure IYFourCochain (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- First mixed $\mathrm{IY}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 3}$. -/
  iy1 : T4 k V →ₗ[k] T3 k V
  /-- Second mixed $\mathrm{IY}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 2}$. -/
  iy2 : T4 k V →ₗ[k] T2 k V
  /-- Third mixed $\mathrm{IY}$ $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 2}$. -/
  iy3 : T4 k V →ₗ[k] T2 k V

/-- Yang–Baxter Hochschild $4$-cochain space $C^4_{\mathrm{YBH}}(V, V)$ combining Yang–Baxter,
mixed $\mathrm{YI}$, mixed $\mathrm{IY}$, and Hochschild $4$-cochain components. -/
@[ext] structure YBHFourCochain (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The Yang–Baxter $4$-cochain component $V^{\otimes 4} \to_k V^{\otimes 4}$. -/
  yb : C4YB k V
  /-- The mixed $\mathrm{YI}$ $4$-cochain component. -/
  yi : YIFourCochain k V
  /-- The mixed $\mathrm{IY}$ $4$-cochain component. -/
  iy : IYFourCochain k V
  /-- The Hochschild $4$-cochain component $V^{\otimes 4} \to_k V$. -/
  mul : C4H k V

/-- Alias for the Yang–Baxter Hochschild $4$-cochain space $C^4_{\mathrm{YBH}}(V, V)$. -/
abbrev C4YBH := YBHFourCochain

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

namespace YIFourCochain

instance : Zero (YIFourCochain k V) := ⟨⟨0, 0, 0⟩⟩
instance : Add (YIFourCochain k V) := ⟨fun c d ↦ ⟨c.yi1 + d.yi1, c.yi2 + d.yi2, c.yi3 + d.yi3⟩⟩
instance : Neg (YIFourCochain k V) := ⟨fun c ↦ ⟨-c.yi1, -c.yi2, -c.yi3⟩⟩
instance : Sub (YIFourCochain k V) := ⟨fun c d ↦ ⟨c.yi1 - d.yi1, c.yi2 - d.yi2, c.yi3 - d.yi3⟩⟩
instance : SMul ℕ (YIFourCochain k V) := ⟨fun n c ↦ ⟨n • c.yi1, n • c.yi2, n • c.yi3⟩⟩
instance : SMul ℤ (YIFourCochain k V) := ⟨fun z c ↦ ⟨z • c.yi1, z • c.yi2, z • c.yi3⟩⟩
instance : SMul k (YIFourCochain k V) := ⟨fun r c ↦ ⟨r • c.yi1, r • c.yi2, r • c.yi3⟩⟩

@[simp] theorem zero_yi1 : (0 : YIFourCochain k V).yi1 = 0 := rfl
@[simp] theorem zero_yi2 : (0 : YIFourCochain k V).yi2 = 0 := rfl
@[simp] theorem zero_yi3 : (0 : YIFourCochain k V).yi3 = 0 := rfl
@[simp] theorem add_yi1 (c d : YIFourCochain k V) : (c + d).yi1 = c.yi1 + d.yi1 := rfl
@[simp] theorem add_yi2 (c d : YIFourCochain k V) : (c + d).yi2 = c.yi2 + d.yi2 := rfl
@[simp] theorem add_yi3 (c d : YIFourCochain k V) : (c + d).yi3 = c.yi3 + d.yi3 := rfl
@[simp] theorem neg_yi1 (c : YIFourCochain k V) : (-c).yi1 = -c.yi1 := rfl
@[simp] theorem neg_yi2 (c : YIFourCochain k V) : (-c).yi2 = -c.yi2 := rfl
@[simp] theorem neg_yi3 (c : YIFourCochain k V) : (-c).yi3 = -c.yi3 := rfl
@[simp] theorem sub_yi1 (c d : YIFourCochain k V) : (c - d).yi1 = c.yi1 - d.yi1 := rfl
@[simp] theorem sub_yi2 (c d : YIFourCochain k V) : (c - d).yi2 = c.yi2 - d.yi2 := rfl
@[simp] theorem sub_yi3 (c d : YIFourCochain k V) : (c - d).yi3 = c.yi3 - d.yi3 := rfl
@[simp] theorem smul_yi1 (r : k) (c : YIFourCochain k V) : (r • c).yi1 = r • c.yi1 := rfl
@[simp] theorem smul_yi2 (r : k) (c : YIFourCochain k V) : (r • c).yi2 = r • c.yi2 := rfl
@[simp] theorem smul_yi3 (r : k) (c : YIFourCochain k V) : (r • c).yi3 = r • c.yi3 := rfl

instance : AddCommGroup (YIFourCochain k V) :=
  Function.Injective.addCommGroup (fun c ↦ (c.yi1, c.yi2, c.yi3))
    (fun _ _ h ↦ YIFourCochain.ext (congr_arg Prod.fst h)
      (congr_arg (Prod.fst ∘ Prod.snd) h) (congr_arg (Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module k (YIFourCochain k V) :=
  Function.Injective.module k
    { toFun := fun c ↦ (c.yi1, c.yi2, c.yi3), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ YIFourCochain.ext (congr_arg Prod.fst h)
      (congr_arg (Prod.fst ∘ Prod.snd) h) (congr_arg (Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

end YIFourCochain

namespace IYFourCochain

instance : Zero (IYFourCochain k V) := ⟨⟨0, 0, 0⟩⟩
instance : Add (IYFourCochain k V) := ⟨fun c d ↦ ⟨c.iy1 + d.iy1, c.iy2 + d.iy2, c.iy3 + d.iy3⟩⟩
instance : Neg (IYFourCochain k V) := ⟨fun c ↦ ⟨-c.iy1, -c.iy2, -c.iy3⟩⟩
instance : Sub (IYFourCochain k V) := ⟨fun c d ↦ ⟨c.iy1 - d.iy1, c.iy2 - d.iy2, c.iy3 - d.iy3⟩⟩
instance : SMul ℕ (IYFourCochain k V) := ⟨fun n c ↦ ⟨n • c.iy1, n • c.iy2, n • c.iy3⟩⟩
instance : SMul ℤ (IYFourCochain k V) := ⟨fun z c ↦ ⟨z • c.iy1, z • c.iy2, z • c.iy3⟩⟩
instance : SMul k (IYFourCochain k V) := ⟨fun r c ↦ ⟨r • c.iy1, r • c.iy2, r • c.iy3⟩⟩

@[simp] theorem zero_iy1 : (0 : IYFourCochain k V).iy1 = 0 := rfl
@[simp] theorem zero_iy2 : (0 : IYFourCochain k V).iy2 = 0 := rfl
@[simp] theorem zero_iy3 : (0 : IYFourCochain k V).iy3 = 0 := rfl
@[simp] theorem add_iy1 (c d : IYFourCochain k V) : (c + d).iy1 = c.iy1 + d.iy1 := rfl
@[simp] theorem add_iy2 (c d : IYFourCochain k V) : (c + d).iy2 = c.iy2 + d.iy2 := rfl
@[simp] theorem add_iy3 (c d : IYFourCochain k V) : (c + d).iy3 = c.iy3 + d.iy3 := rfl
@[simp] theorem neg_iy1 (c : IYFourCochain k V) : (-c).iy1 = -c.iy1 := rfl
@[simp] theorem neg_iy2 (c : IYFourCochain k V) : (-c).iy2 = -c.iy2 := rfl
@[simp] theorem neg_iy3 (c : IYFourCochain k V) : (-c).iy3 = -c.iy3 := rfl
@[simp] theorem sub_iy1 (c d : IYFourCochain k V) : (c - d).iy1 = c.iy1 - d.iy1 := rfl
@[simp] theorem sub_iy2 (c d : IYFourCochain k V) : (c - d).iy2 = c.iy2 - d.iy2 := rfl
@[simp] theorem sub_iy3 (c d : IYFourCochain k V) : (c - d).iy3 = c.iy3 - d.iy3 := rfl
@[simp] theorem smul_iy1 (r : k) (c : IYFourCochain k V) : (r • c).iy1 = r • c.iy1 := rfl
@[simp] theorem smul_iy2 (r : k) (c : IYFourCochain k V) : (r • c).iy2 = r • c.iy2 := rfl
@[simp] theorem smul_iy3 (r : k) (c : IYFourCochain k V) : (r • c).iy3 = r • c.iy3 := rfl

instance : AddCommGroup (IYFourCochain k V) :=
  Function.Injective.addCommGroup (fun c ↦ (c.iy1, c.iy2, c.iy3))
    (fun _ _ h ↦ IYFourCochain.ext (congr_arg Prod.fst h)
      (congr_arg (Prod.fst ∘ Prod.snd) h) (congr_arg (Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module k (IYFourCochain k V) :=
  Function.Injective.module k
    { toFun := fun c ↦ (c.iy1, c.iy2, c.iy3), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ IYFourCochain.ext (congr_arg Prod.fst h)
      (congr_arg (Prod.fst ∘ Prod.snd) h) (congr_arg (Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

end IYFourCochain

namespace YBHFourCochain

instance : Zero (YBHFourCochain k V) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (YBHFourCochain k V) :=
  ⟨fun c d ↦ ⟨c.yb + d.yb, c.yi + d.yi, c.iy + d.iy, c.mul + d.mul⟩⟩
instance : Neg (YBHFourCochain k V) := ⟨fun c ↦ ⟨-c.yb, -c.yi, -c.iy, -c.mul⟩⟩
instance : Sub (YBHFourCochain k V) :=
  ⟨fun c d ↦ ⟨c.yb - d.yb, c.yi - d.yi, c.iy - d.iy, c.mul - d.mul⟩⟩
instance : SMul ℕ (YBHFourCochain k V) := ⟨fun n c ↦ ⟨n • c.yb, n • c.yi, n • c.iy, n • c.mul⟩⟩
instance : SMul ℤ (YBHFourCochain k V) := ⟨fun z c ↦ ⟨z • c.yb, z • c.yi, z • c.iy, z • c.mul⟩⟩
instance : SMul k (YBHFourCochain k V) := ⟨fun r c ↦ ⟨r • c.yb, r • c.yi, r • c.iy, r • c.mul⟩⟩

@[simp] theorem zero_yb : (0 : YBHFourCochain k V).yb = 0 := rfl
@[simp] theorem zero_yi : (0 : YBHFourCochain k V).yi = 0 := rfl
@[simp] theorem zero_iy : (0 : YBHFourCochain k V).iy = 0 := rfl
@[simp] theorem zero_mul : (0 : YBHFourCochain k V).mul = 0 := rfl
@[simp] theorem add_yb (c d : YBHFourCochain k V) : (c + d).yb = c.yb + d.yb := rfl
@[simp] theorem add_yi (c d : YBHFourCochain k V) : (c + d).yi = c.yi + d.yi := rfl
@[simp] theorem add_iy (c d : YBHFourCochain k V) : (c + d).iy = c.iy + d.iy := rfl
@[simp] theorem add_mul (c d : YBHFourCochain k V) : (c + d).mul = c.mul + d.mul := rfl
@[simp] theorem neg_yb (c : YBHFourCochain k V) : (-c).yb = -c.yb := rfl
@[simp] theorem neg_yi (c : YBHFourCochain k V) : (-c).yi = -c.yi := rfl
@[simp] theorem neg_iy (c : YBHFourCochain k V) : (-c).iy = -c.iy := rfl
@[simp] theorem neg_mul (c : YBHFourCochain k V) : (-c).mul = -c.mul := rfl
@[simp] theorem sub_yb (c d : YBHFourCochain k V) : (c - d).yb = c.yb - d.yb := rfl
@[simp] theorem sub_yi (c d : YBHFourCochain k V) : (c - d).yi = c.yi - d.yi := rfl
@[simp] theorem sub_iy (c d : YBHFourCochain k V) : (c - d).iy = c.iy - d.iy := rfl
@[simp] theorem sub_mul (c d : YBHFourCochain k V) : (c - d).mul = c.mul - d.mul := rfl
@[simp] theorem smul_yb (r : k) (c : YBHFourCochain k V) : (r • c).yb = r • c.yb := rfl
@[simp] theorem smul_yi (r : k) (c : YBHFourCochain k V) : (r • c).yi = r • c.yi := rfl
@[simp] theorem smul_iy (r : k) (c : YBHFourCochain k V) : (r • c).iy = r • c.iy := rfl
@[simp] theorem smul_mul (r : k) (c : YBHFourCochain k V) : (r • c).mul = r • c.mul := rfl

instance : AddCommGroup (YBHFourCochain k V) :=
  Function.Injective.addCommGroup (fun c ↦ (c.yb, c.yi, c.iy, c.mul))
    (fun _ _ h ↦ YBHFourCochain.ext (congr_arg Prod.fst h) (congr_arg (Prod.fst ∘ Prod.snd) h)
      (congr_arg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
      (congr_arg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module k (YBHFourCochain k V) :=
  Function.Injective.module k
    { toFun := fun c ↦ (c.yb, c.yi, c.iy, c.mul), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ YBHFourCochain.ext (congr_arg Prod.fst h) (congr_arg (Prod.fst ∘ Prod.snd) h)
      (congr_arg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
      (congr_arg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

end YBHFourCochain

/-- Bundled mixed $\mathrm{YI}$ degree-3 differential
$\delta^3_{\mathrm{YI}} = (\delta^{3,1}_{\mathrm{YI}}, \delta^{3,2}_{\mathrm{YI}},
\delta^{3,3}_{\mathrm{YI}})$ on `YBHThreeCochain k V`. -/
def d3YI (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHThreeCochain k V →ₗ[k] YIFourCochain k V where
  toFun w := ⟨d3YI1 μ R w.yb w.yi, d3YI2 μ R w.yi w.iy, d3YI3 μ R w.yi w.mul⟩
  map_add' u v := by refine YIFourCochain.ext ?_ ?_ ?_ <;> simp
  map_smul' r u := by refine YIFourCochain.ext ?_ ?_ ?_ <;> simp

theorem d3YI_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    d3YI μ R w = ⟨d3YI1 μ R w.yb w.yi, d3YI2 μ R w.yi w.iy, d3YI3 μ R w.yi w.mul⟩ := rfl
@[simp] theorem d3YI_yi1 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YI μ R w).yi1 = d3YI1 μ R w.yb w.yi := rfl
@[simp] theorem d3YI_yi2 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YI μ R w).yi2 = d3YI2 μ R w.yi w.iy := rfl
@[simp] theorem d3YI_yi3 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YI μ R w).yi3 = d3YI3 μ R w.yi w.mul := rfl

/-- Bundled mixed $\mathrm{IY}$ degree-3 differential
$\delta^3_{\mathrm{IY}} = (\delta^{3,1}_{\mathrm{IY}}, \delta^{3,2}_{\mathrm{IY}},
\delta^{3,3}_{\mathrm{IY}})$ on `YBHThreeCochain k V`. -/
def d3IY (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHThreeCochain k V →ₗ[k] IYFourCochain k V where
  toFun w := ⟨d3IY1 μ R w.yb w.iy, d3IY2 μ R w.yi w.iy, d3IY3 μ R w.iy w.mul⟩
  map_add' u v := by refine IYFourCochain.ext ?_ ?_ ?_ <;> simp
  map_smul' r u := by refine IYFourCochain.ext ?_ ?_ ?_ <;> simp

theorem d3IY_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    d3IY μ R w = ⟨d3IY1 μ R w.yb w.iy, d3IY2 μ R w.yi w.iy, d3IY3 μ R w.iy w.mul⟩ := rfl
@[simp] theorem d3IY_iy1 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3IY μ R w).iy1 = d3IY1 μ R w.yb w.iy := rfl
@[simp] theorem d3IY_iy2 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3IY μ R w).iy2 = d3IY2 μ R w.yi w.iy := rfl
@[simp] theorem d3IY_iy3 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3IY μ R w).iy3 = d3IY3 μ R w.iy w.mul := rfl

/-- Bundled degree-3 Yang–Baxter Hochschild differential
$\delta^3_{\mathrm{YBH}} : C^3_{\mathrm{YBH}}(V, V) \to_k C^4_{\mathrm{YBH}}(V, V)$. -/
def d3YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHThreeCochain k V →ₗ[k] YBHFourCochain k V where
  toFun w := ⟨d3YB R w.yb, d3YI μ R w, d3IY μ R w, d3H μ w.mul⟩
  map_add' u v := by refine YBHFourCochain.ext ?_ ?_ ?_ ?_ <;> simp
  map_smul' r u := by refine YBHFourCochain.ext ?_ ?_ ?_ ?_ <;> simp

theorem d3YBH_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    d3YBH μ R w = ⟨d3YB R w.yb, d3YI μ R w, d3IY μ R w, d3H μ w.mul⟩ := rfl
@[simp] theorem d3YBH_yb (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YBH μ R w).yb = d3YB R w.yb := rfl
@[simp] theorem d3YBH_yi (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YBH μ R w).yi = d3YI μ R w := rfl
@[simp] theorem d3YBH_iy (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YBH μ R w).iy = d3IY μ R w := rfl
@[simp] theorem d3YBH_mul (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (w : YBHThreeCochain k V) :
    (d3YBH μ R w).mul = d3H μ w.mul := rfl

end FourCochainSpaces

section DeformTensorBridge

/-- Degree-1 tensor identification on `DeformMod k V m`. -/
noncomputable def deformT1Equiv (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    DeformMod k V m ≃ₗ[TruncSeries k m] DeformMod k V m :=
  LinearEquiv.refl (TruncSeries k m) (DeformMod k V m)
/-- Canonical `TruncSeries k m`-linear equivalence `DeformMod k (T2 k V) m ≃ₗ T2 ...`. -/
noncomputable def deformT2Equiv (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    DeformMod k (T2 k V) m ≃ₗ[TruncSeries k m] T2 (TruncSeries k m) (DeformMod k V m) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k m) V V
theorem deformT2Equiv_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    deformT2Equiv k V m =
      TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k m) V V := rfl
/-- Canonical `TruncSeries k m`-linear equivalence `DeformMod k (T3 k V) m ≃ₗ T3 ...`. -/
noncomputable def deformT3Equiv (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    DeformMod k (T3 k V) m ≃ₗ[TruncSeries k m] T3 (TruncSeries k m) (DeformMod k V m) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k m) (T2 k V) V).trans
    (LinearEquiv.rTensor (DeformMod k V m) (deformT2Equiv k V m))
/-- Canonical `TruncSeries k m`-linear equivalence `DeformMod k (T4 k V) m ≃ₗ T4 ...`. -/
noncomputable def deformT4Equiv (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    DeformMod k (T4 k V) m ≃ₗ[TruncSeries k m] T4 (TruncSeries k m) (DeformMod k V m) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k m) (T3 k V) V).trans
    (LinearEquiv.rTensor (DeformMod k V m) (deformT3Equiv k V m))

/-- Base change of a $k$-linear map `f : U →ₗ[k] W` across `TruncSeries k m`-linear identifications
`eU : DeformMod k U m ≃ₗ[TruncSeries k m] P` and `eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q`. -/
noncomputable def deformBaseChange {k U W P Q : Type*} [CommRing k]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] {m : ℕ}
    [AddCommMonoid P] [Module (TruncSeries k m) P] [AddCommMonoid Q] [Module (TruncSeries k m) Q]
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (f : U →ₗ[k] W) : P →ₗ[TruncSeries k m] Q :=
  eW.toLinearMap ∘ₗ f.baseChange (TruncSeries k m) ∘ₗ eU.symm.toLinearMap

/-- Extraction of the $i$-th `hbar` coefficient of a `TruncSeries k m`-linear map `F : P →ₗ Q`
across identifications `eU` and `eW`. -/
noncomputable def deformMapCoeff {k U W P Q : Type*} [CommRing k]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] {m : ℕ}
    [AddCommMonoid P] [Module (TruncSeries k m) P] [AddCommMonoid Q] [Module (TruncSeries k m) Q]
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : P →ₗ[TruncSeries k m] Q) (i : Fin (m + 1)) : U →ₗ[k] W :=
  deformHomEquiv m (eW.symm.toLinearMap ∘ₗ F ∘ₗ eU.toLinearMap) i

section GenericBridgeLemmas

variable {k U W Z P Q S : Type*} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
  {m : ℕ} [AddCommMonoid P] [Module (TruncSeries k m) P]
  [AddCommMonoid Q] [Module (TruncSeries k m) Q]

theorem deformBaseChange_comp [AddCommMonoid S] [Module (TruncSeries k m) S]
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (eZ : DeformMod k Z m ≃ₗ[TruncSeries k m] S) (g : W →ₗ[k] Z) (f : U →ₗ[k] W) :
    deformBaseChange eW eZ g ∘ₗ deformBaseChange eU eW f = deformBaseChange eU eZ (g ∘ₗ f) := by
  ext x; simp [deformBaseChange, LinearMap.baseChange_comp]

@[simp] theorem deformBaseChange_zero
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q) :
    deformBaseChange eU eW (0 : U →ₗ[k] W) = 0 := by simp [deformBaseChange]

@[simp] theorem deformBaseChange_add
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (f g : U →ₗ[k] W) :
    deformBaseChange eU eW (f + g) = deformBaseChange eU eW f + deformBaseChange eU eW g := by
  simp [deformBaseChange, LinearMap.add_comp, LinearMap.comp_add]

@[simp] theorem deformMapCoeff_zero
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (i : Fin (m + 1)) :
    deformMapCoeff eU eW (0 : P →ₗ[TruncSeries k m] Q) i = 0 := by simp [deformMapCoeff]

@[simp] theorem deformMapCoeff_add
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F G : P →ₗ[TruncSeries k m] Q) (i : Fin (m + 1)) :
    deformMapCoeff eU eW (F + G) i = deformMapCoeff eU eW F i + deformMapCoeff eU eW G i := by
  simp [deformMapCoeff, LinearMap.add_comp, LinearMap.comp_add]

theorem deformMapCoeff_sum {ι : Type*} (s : Finset ι)
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : ι → (P →ₗ[TruncSeries k m] Q)) (i : Fin (m + 1)) :
    deformMapCoeff eU eW (∑ a ∈ s, F a) i = ∑ a ∈ s, deformMapCoeff eU eW (F a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem deformMapCoeff_smul_deformBaseChange
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (r : TruncSeries k m) (f : U →ₗ[k] W) (i : Fin (m + 1)) :
    deformMapCoeff eU eW (r • deformBaseChange eU eW f) i = coeff k m i r • f := by
  have hcancel : eW.symm.toLinearMap ∘ₗ (r • deformBaseChange eU eW f) ∘ₗ eU.toLinearMap =
      r • f.baseChange (TruncSeries k m) := by ext x; simp [deformBaseChange]
  rw [deformMapCoeff, hcancel]; ext u; simp [TensorProduct.smul_tmul']

theorem deformMapCoeff_hbar_pow_smul
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (d : ℕ) (f : U →ₗ[k] W) (i : Fin (m + 1)) :
    deformMapCoeff eU eW (((hbar k m) ^ d) • deformBaseChange eU eW f) i =
      if (i : ℕ) = d then f else 0 := by
  rw [deformMapCoeff_smul_deformBaseChange, coeff_hbar_pow]; split_ifs <;> simp

@[simp] theorem deformMapCoeff_zero_deformBaseChange
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (f : U →ₗ[k] W) : deformMapCoeff eU eW (deformBaseChange eU eW f) 0 = f := by
  simpa using deformMapCoeff_hbar_pow_smul eU eW 0 f 0

theorem deformMap_eq_zero_iff
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : P →ₗ[TruncSeries k m] Q) : F = 0 ↔ ∀ i : Fin (m + 1), deformMapCoeff eU eW F i = 0 := by
  refine ⟨by rintro rfl i; simp, fun h ↦ ?_⟩
  have h1 := (deformHomEquiv m).map_eq_zero_iff.mp (funext h)
  ext p; simpa using LinearMap.congr_fun h1 (eU.symm p)

theorem deformMap_ext
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    {F G : P →ₗ[TruncSeries k m] Q}
    (h : ∀ i : Fin (m + 1), deformMapCoeff eU eW F i = deformMapCoeff eU eW G i) : F = G := by
  have h1 := (deformHomEquiv m).injective (funext h)
  ext p; simpa using LinearMap.congr_fun h1 (eU.symm p)

@[simp] theorem deformMapCoeff_neg {Q' : Type*} [AddCommGroup Q'] [Module (TruncSeries k m) Q']
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q')
    (F : P →ₗ[TruncSeries k m] Q') (i : Fin (m + 1)) :
    deformMapCoeff eU eW (-F) i = -deformMapCoeff eU eW F i := by ext u; simp [deformMapCoeff]

@[simp] theorem deformMapCoeff_sub {Q' : Type*} [AddCommGroup Q'] [Module (TruncSeries k m) Q']
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q')
    (F G : P →ₗ[TruncSeries k m] Q') (i : Fin (m + 1)) :
    deformMapCoeff eU eW (F - G) i = deformMapCoeff eU eW F i - deformMapCoeff eU eW G i := by
  ext u; simp [deformMapCoeff]

private lemma deformModEquiv_hbar_smul_zero (x : DeformMod k W m) :
    deformModEquiv k W m (hbar k m • x) 0 = 0 := by
  conv_lhs => rw [deformMod_eq_sum x]
  rw [Finset.smul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, ← pow_succ', deformModEquiv_hbar_pow_nat_tmul]; simp

private lemma hbar_pow_smul_deformMod (x : DeformMod k W m) :
    ((hbar k m) ^ m) • x = ((hbar k m) ^ m) ⊗ₜ[k] deformModEquiv k W m x 0 := by
  conv_lhs => rw [deformMod_eq_sum x]
  rw [Fin.sum_univ_succ, smul_add, Finset.smul_sum]
  have htail : ∑ i : Fin m, ((hbar k m) ^ m) •
      (((hbar k m) ^ (i.succ : ℕ)) ⊗ₜ[k] deformModEquiv k W m x i.succ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← pow_add,
      hbar_pow_of_le (by simp [Fin.val_succ]), TensorProduct.zero_tmul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp] theorem deformMapCoeff_zero_hbar_smul
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : P →ₗ[TruncSeries k m] Q) : deformMapCoeff eU eW (hbar k m • F) 0 = 0 := by
  ext u; simpa [deformMapCoeff] using deformModEquiv_hbar_smul_zero (eW.symm (F (eU (1 ⊗ₜ[k] u))))

theorem hbar_pow_smul_eq_deformBaseChange
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : P →ₗ[TruncSeries k m] Q) :
    ((hbar k m) ^ m) • F =
      ((hbar k m) ^ m) • deformBaseChange eU eW (deformMapCoeff eU eW F 0) := by
  apply deformMap_ext eU eW; intro i
  rw [deformMapCoeff_hbar_pow_smul]; ext u
  simp only [deformMapCoeff, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.smul_apply, map_smul, deformHomEquiv_apply_apply, hbar_pow_smul_deformMod,
    deformModEquiv_hbar_pow_nat_tmul]
  split_ifs <;> simp

end GenericBridgeLemmas

section TensorPowerCompatibilities

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {m : ℕ}

theorem deformBaseChange_two_one_eq (f : T2 k V →ₗ[k] V) :
    deformBaseChange (deformT2Equiv k V m) (deformT1Equiv k V m) f = baseChangeBilinear f := rfl

theorem deformBaseChange_two_two_eq (g : T2 k V →ₗ[k] T2 k V) :
    deformBaseChange (deformT2Equiv k V m) (deformT2Equiv k V m) g = baseChangeTensorEnd g := rfl

private lemma deformBaseChange_eq_iff {U W P Q : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [AddCommMonoid P] [Module (TruncSeries k m) P]
    [AddCommMonoid Q] [Module (TruncSeries k m) Q]
    (eU : DeformMod k U m ≃ₗ[TruncSeries k m] P) (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : P →ₗ[TruncSeries k m] Q) (f : U →ₗ[k] W) :
    F = deformBaseChange eU eW f ↔
      ∀ u : U, F (eU ((1 : TruncSeries k m) ⊗ₜ[k] u)) = eW ((1 : TruncSeries k m) ⊗ₜ[k] f u) := by
  constructor
  · rintro rfl u; simp [deformBaseChange]
  · intro h
    have hcomp : eW.symm.toLinearMap ∘ₗ F ∘ₗ eU.toLinearMap = f.baseChange (TruncSeries k m) := by
      apply TensorProduct.AlgebraTensorModule.ext; intro r u
      have hr : r ⊗ₜ[k] u = r • ((1 : TruncSeries k m) ⊗ₜ[k] u) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul]; simp [h u]
    ext p; simpa [deformBaseChange] using congr_arg eW (LinearMap.congr_fun hcomp (eU.symm p))

private lemma deformBaseChange_eq_of_t3 {W Q : Type*} [AddCommGroup W] [Module k W]
    [AddCommMonoid Q] [Module (TruncSeries k m) Q] (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : T3 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m] Q) (f : T3 k V →ₗ[k] W)
    (h : ∀ x y z : V, F (deformT3Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) =
      eW ((1 : TruncSeries k m) ⊗ₜ[k] f ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) :
    F = deformBaseChange (deformT3Equiv k V m) eW f := by
  rw [deformBaseChange_eq_iff]; intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul s z =>
    induction s using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
    | tmul x y => exact h x y z

private lemma deformBaseChange_eq_of_t4 {W Q : Type*} [AddCommGroup W] [Module k W]
    [AddCommMonoid Q] [Module (TruncSeries k m) Q] (eW : DeformMod k W m ≃ₗ[TruncSeries k m] Q)
    (F : T4 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m] Q) (f : T4 k V →ₗ[k] W)
    (h : ∀ x y z w : V,
      F (deformT4Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w))) =
        eW ((1 : TruncSeries k m) ⊗ₜ[k] f (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w))) :
    F = deformBaseChange (deformT4Equiv k V m) eW f := by
  rw [deformBaseChange_eq_iff]; intro q
  induction q using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul t w =>
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
    | tmul s z =>
      induction s using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
      | tmul x y => exact h x y z w

private lemma deformT2Equiv_one_tmul (x y : V) :
    deformT2Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      ((1 : TruncSeries k m) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k m]
        ((1 : TruncSeries k m) ⊗ₜ[k] y) := by simp [deformT2Equiv]
private lemma deformT3Equiv_one_tmul_left (s : T2 k V) (z : V) :
    deformT3Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] (s ⊗ₜ[k] z)) =
      deformT2Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] s) ⊗ₜ[TruncSeries k m]
        ((1 : TruncSeries k m) ⊗ₜ[k] z) := by simp [deformT3Equiv]
private lemma deformT4Equiv_one_tmul_left (t : T3 k V) (w : V) :
    deformT4Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] (t ⊗ₜ[k] w)) =
      deformT3Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] t) ⊗ₜ[TruncSeries k m]
        ((1 : TruncSeries k m) ⊗ₜ[k] w) := by simp [deformT4Equiv]

private lemma deformT3Equiv_assoc_symm (x : V) (s : T2 k V) :
    deformT3Equiv k V m
        ((1 : TruncSeries k m) ⊗ₜ[k] (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] s)) =
      (TensorProduct.assoc (TruncSeries k m) (DeformMod k V m) (DeformMod k V m)
        (DeformMod k V m)).symm (((1 : TruncSeries k m) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k m]
          deformT2Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] s)) := by
  induction s using TensorProduct.inductionOn with
  | tmul y z => simp [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

private lemma deformT4Equiv_assoc31_symm (x : V) (t : T3 k V) :
    deformT4Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] (assoc31 k V).symm (x ⊗ₜ[k] t)) =
      (assoc31 (TruncSeries k m) (DeformMod k V m)).symm
        (((1 : TruncSeries k m) ⊗ₜ[k] x) ⊗ₜ[TruncSeries k m]
          deformT3Equiv k V m ((1 : TruncSeries k m) ⊗ₜ[k] t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul s w =>
    induction s using TensorProduct.inductionOn with
    | tmul y z =>
      simp [deformT4Equiv_one_tmul_left, deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul]
    | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

theorem leg12_deformBaseChange (R : T2 k V →ₗ[k] T2 k V) :
    leg12 (baseChangeTensorEnd (n := m) R) =
      deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) (leg12 R) :=
  deformBaseChange_eq_of_t3 _ _ _ fun _ _ _ ↦ by simp [deformT3Equiv_one_tmul_left, deformT2Equiv]
theorem leg23_deformBaseChange (R : T2 k V →ₗ[k] T2 k V) :
    leg23 (baseChangeTensorEnd (n := m) R) =
      deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) (leg23 R) :=
  deformBaseChange_eq_of_t3 _ _ _ fun x y z ↦ by
    rw [leg23_tmul, deformT3Equiv_assoc_symm]; simp [deformT3Equiv_one_tmul_left, deformT2Equiv]
theorem mul12_deformBaseChange (μ : T2 k V →ₗ[k] V) :
    mul12 (baseChangeBilinear (n := m) μ) =
      deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) (mul12 μ) :=
  deformBaseChange_eq_of_t3 _ _ _ fun _ _ _ ↦ by
    simp [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul]
theorem mul23_deformBaseChange (μ : T2 k V →ₗ[k] V) :
    mul23 (baseChangeBilinear (n := m) μ) =
      deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) (mul23 μ) :=
  deformBaseChange_eq_of_t3 _ _ _ fun _ _ _ ↦ by
    simp [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul]

theorem end123_4_deformBaseChange (β : T3 k V →ₗ[k] T3 k V) :
    end123_4 (deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) β) =
      deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (end123_4 β) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [end123_4_tmul, deformT4Equiv_one_tmul_left, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, end123_4_tmul]; congr 1
    simpa [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT3Equiv k V m) _ β).mp rfl
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

theorem end234_4_deformBaseChange (β : T3 k V →ₗ[k] T3 k V) :
    end234_4 (deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) β) =
      deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (end234_4 β) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [end234_4_tmul, deformT4Equiv_assoc31_symm, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, end234_4_tmul]; congr 2
    simpa [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT3Equiv k V m) _ β).mp rfl
        ((y ⊗ₜ[k] z) ⊗ₜ[k] w)

theorem leg12_4_baseChangeTensorEnd (R : T2 k V →ₗ[k] T2 k V) :
    leg12_4 (baseChangeTensorEnd (n := m) R) =
      deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (leg12_4 R) := by
  rw [← end123_4_leg12, leg12_deformBaseChange, end123_4_deformBaseChange, end123_4_leg12]

theorem leg23_4_baseChangeTensorEnd (R : T2 k V →ₗ[k] T2 k V) :
    leg23_4 (baseChangeTensorEnd (n := m) R) =
      deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (leg23_4 R) := by
  rw [← end123_4_leg23, leg23_deformBaseChange, end123_4_deformBaseChange, end123_4_leg23]

theorem leg34_4_baseChangeTensorEnd (R : T2 k V →ₗ[k] T2 k V) :
    leg34_4 (baseChangeTensorEnd (n := m) R) =
      deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (leg34_4 R) := by
  rw [← end234_4_leg23, leg23_deformBaseChange, end234_4_deformBaseChange, end234_4_leg23]

theorem map12_4_deformBaseChange (α : T3 k V →ₗ[k] T2 k V) :
    map12_4 (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α) =
      deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (map12_4 α) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [map12_4_tmul, deformT3Equiv_one_tmul_left, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, map12_4_tmul]; congr 1
    simpa [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT2Equiv k V m) _ α).mp rfl
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

theorem map23_4_deformBaseChange (α : T3 k V →ₗ[k] T2 k V) :
    map23_4 (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α) =
      deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (map23_4 α) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [map23_4_tmul, deformT3Equiv_assoc_symm, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, map23_4_tmul]; congr 2
    simpa [deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT2Equiv k V m) _ α).mp rfl
        ((y ⊗ₜ[k] z) ⊗ₜ[k] w)

theorem mul12_4_baseChangeBilinear (μ : T2 k V →ₗ[k] V) :
    mul12_4 (baseChangeBilinear (n := m) μ) =
      deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (mul12_4 μ) := by
  rw [← map12_4_mul12, mul12_deformBaseChange, map12_4_deformBaseChange, map12_4_mul12]

theorem mul23_4_baseChangeBilinear (μ : T2 k V →ₗ[k] V) :
    mul23_4 (baseChangeBilinear (n := m) μ) =
      deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (mul23_4 μ) := by
  rw [← map12_4_mul23, mul23_deformBaseChange, map12_4_deformBaseChange, map12_4_mul23]

theorem mul34_4_baseChangeBilinear (μ : T2 k V →ₗ[k] V) :
    mul34_4 (baseChangeBilinear (n := m) μ) =
      deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (mul34_4 μ) := by
  rw [← map23_4_mul23, mul23_deformBaseChange, map23_4_deformBaseChange, map23_4_mul23]

theorem eval123_4_deformBaseChange (γ : T3 k V →ₗ[k] V) :
    eval123_4 (deformBaseChange (deformT3Equiv k V m) (deformT1Equiv k V m) γ) =
      deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (eval123_4 γ) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [eval123_4_tmul, deformT2Equiv_one_tmul, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, eval123_4_tmul]; congr 1
    simpa [deformT1Equiv, deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT1Equiv k V m) _ γ).mp rfl
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

theorem eval234_4_deformBaseChange (γ : T3 k V →ₗ[k] V) :
    eval234_4 (deformBaseChange (deformT3Equiv k V m) (deformT1Equiv k V m) γ) =
      deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (eval234_4 γ) :=
  deformBaseChange_eq_of_t4 _ _ _ fun x y z w ↦ by
    rw [eval234_4_tmul, deformT2Equiv_one_tmul, deformT4Equiv_one_tmul_left,
      deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul, eval234_4_tmul]; congr 1
    simpa [deformT1Equiv, deformT3Equiv_one_tmul_left, deformT2Equiv_one_tmul] using
      (deformBaseChange_eq_iff (deformT3Equiv k V m) (deformT1Equiv k V m) _ γ).mp rfl
        ((y ⊗ₜ[k] z) ⊗ₜ[k] w)

end TensorPowerCompatibilities

section TopDegreeD3Bridge

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {m : ℕ}
  (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
  (M₁ : T2 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m] DeformMod k V m)
  (B₁ : T2 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m]
    T2 (TruncSeries k m) (DeformMod k V m))

theorem hbar_pow_smul_d3YB_eq (β : T3 k V →ₗ[k] T3 k V) :
    (hbar k m ^ m) • d3YB (baseChangeTensorEnd R + hbar k m • B₁)
        (deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) β) =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m) (d3YB R β) := by
  let _ : AddCommGroup (T3 (TruncSeries k m) (DeformMod k V m)) := inferInstance
  let _ : AddCommGroup (T4 (TruncSeries k m) (DeformMod k V m)) := inferInstance
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT4Equiv k V m)]
  congr 2; rw [d3YB_def, d3YB_def]
  simp [leg12_4_baseChangeTensorEnd, leg23_4_baseChangeTensorEnd, leg34_4_baseChangeTensorEnd,
    end123_4_deformBaseChange, end234_4_deformBaseChange, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3YI1_eq (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) :
    (hbar k m ^ m) •
        d3YI1 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) β)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α) =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (d3YI1 μ R β α) := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m)]
  congr 2; rw [d3YI1_def, d3YI1_def]
  simp [leg12_deformBaseChange, leg23_deformBaseChange, leg12_4_baseChangeTensorEnd,
    leg23_4_baseChangeTensorEnd, leg34_4_baseChangeTensorEnd, mul12_4_baseChangeBilinear,
    mul34_4_baseChangeBilinear, map12_4_deformBaseChange, map23_4_deformBaseChange,
    end123_4_deformBaseChange, end234_4_deformBaseChange, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3IY1_eq (β : T3 k V →ₗ[k] T3 k V) (α' : T3 k V →ₗ[k] T2 k V) :
    (hbar k m ^ m) •
        d3IY1 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT3Equiv k V m) β)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α') =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m) (d3IY1 μ R β α') := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT3Equiv k V m)]
  congr 2; rw [d3IY1_def, d3IY1_def]
  simp [leg12_deformBaseChange, leg23_deformBaseChange, leg12_4_baseChangeTensorEnd,
    leg23_4_baseChangeTensorEnd, leg34_4_baseChangeTensorEnd, mul12_4_baseChangeBilinear,
    mul34_4_baseChangeBilinear, map12_4_deformBaseChange, map23_4_deformBaseChange,
    end123_4_deformBaseChange, end234_4_deformBaseChange, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3YI2_eq (α α' : T3 k V →ₗ[k] T2 k V) :
    (hbar k m ^ m) •
        d3YI2 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α') =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (d3YI2 μ R α α') := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m)]
  congr 2; rw [d3YI2_def, d3YI2_def]
  simp [mul12_deformBaseChange, mul23_deformBaseChange, leg12_deformBaseChange,
    leg23_deformBaseChange, leg12_4_baseChangeTensorEnd, leg23_4_baseChangeTensorEnd,
    leg34_4_baseChangeTensorEnd, mul12_4_baseChangeBilinear, mul34_4_baseChangeBilinear,
    map12_4_deformBaseChange, map23_4_deformBaseChange, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3IY2_eq (α α' : T3 k V →ₗ[k] T2 k V) :
    (hbar k m ^ m) •
        d3IY2 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α') =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (d3IY2 μ R α α') := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m)]
  congr 2; rw [d3IY2_def, d3IY2_def, d3YI2_def, d3YI2_def]
  simp [mul12_deformBaseChange, mul23_deformBaseChange, leg12_deformBaseChange,
    leg23_deformBaseChange, leg12_4_baseChangeTensorEnd, leg23_4_baseChangeTensorEnd,
    leg34_4_baseChangeTensorEnd, mul12_4_baseChangeBilinear, mul34_4_baseChangeBilinear,
    map12_4_deformBaseChange, map23_4_deformBaseChange, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3YI3_eq (α : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    (hbar k m ^ m) •
        d3YI3 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α)
          (deformBaseChange (deformT3Equiv k V m) (deformT1Equiv k V m) γ) =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (d3YI3 μ R α γ) := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m)]
  congr 2
  rw [d3YI3_def, d3YI3_def, eval123_4_deformBaseChange, eval234_4_deformBaseChange,
    map12_4_deformBaseChange, map23_4_deformBaseChange]
  simp only [mul12_add, mul12_smul, leg23_add, leg23_smul, leg12_4_add, leg12_4_smul,
    leg23_4_add, leg23_4_smul, leg34_4_add, leg34_4_smul, mul23_4_add, mul23_4_smul,
    mul34_4_add, mul34_4_smul, mul12_deformBaseChange, leg23_deformBaseChange,
    leg12_4_baseChangeTensorEnd, leg23_4_baseChangeTensorEnd, leg34_4_baseChangeTensorEnd,
    mul23_4_baseChangeBilinear, mul34_4_baseChangeBilinear]
  simp [← deformBaseChange_two_two_eq, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3IY3_eq (α' : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    (hbar k m ^ m) •
        d3IY3 (baseChangeBilinear μ + hbar k m • M₁) (baseChangeTensorEnd R + hbar k m • B₁)
          (deformBaseChange (deformT3Equiv k V m) (deformT2Equiv k V m) α')
          (deformBaseChange (deformT3Equiv k V m) (deformT1Equiv k V m) γ) =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m) (d3IY3 μ R α' γ) := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT2Equiv k V m)]
  congr 2
  rw [d3IY3_def, d3IY3_def, eval123_4_deformBaseChange, eval234_4_deformBaseChange,
    map12_4_deformBaseChange, map23_4_deformBaseChange]
  simp only [mul23_add, mul23_smul, leg12_add, leg12_smul, leg12_4_add, leg12_4_smul,
    leg23_4_add, leg23_4_smul, leg34_4_add, leg34_4_smul, mul12_4_add, mul12_4_smul,
    mul23_4_add, mul23_4_smul, mul23_deformBaseChange, leg12_deformBaseChange,
    leg12_4_baseChangeTensorEnd, leg23_4_baseChangeTensorEnd, leg34_4_baseChangeTensorEnd,
    mul12_4_baseChangeBilinear, mul23_4_baseChangeBilinear]
  simp [← deformBaseChange_two_two_eq, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_add, deformBaseChange_comp]

theorem hbar_pow_smul_d3H_eq (γ : T3 k V →ₗ[k] V) :
    (hbar k m ^ m) • d3H (baseChangeBilinear μ + hbar k m • M₁)
        (deformBaseChange (deformT3Equiv k V m) (deformT1Equiv k V m) γ) =
      (hbar k m ^ m) •
        deformBaseChange (deformT4Equiv k V m) (deformT1Equiv k V m) (d3H μ γ) := by
  rw [hbar_pow_smul_eq_deformBaseChange (deformT4Equiv k V m) (deformT1Equiv k V m)]
  congr 2
  rw [d3H_def, d3H_def, eval123_4_deformBaseChange, eval234_4_deformBaseChange]
  simp only [mul12_4_add, mul12_4_smul, mul23_4_add, mul23_4_smul, mul34_4_add, mul34_4_smul,
    mul12_4_baseChangeBilinear, mul23_4_baseChangeBilinear, mul34_4_baseChangeBilinear]
  simp [← deformBaseChange_two_one_eq, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, deformBaseChange_comp]

end TopDegreeD3Bridge

section SeriesDefectExpansion

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Evaluation of `ψ : Fin (s + 1) → C2H k V` as $\sum_{i=0}^s \hbar^i \psi_i$. -/
noncomputable def deformMulSum (m : ℕ) {s : ℕ} (ψ : Fin (s + 1) → C2H k V) :
    T2 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m] DeformMod k V m :=
  ∑ i : Fin (s + 1), ((hbar k m) ^ (i : ℕ)) • baseChangeBilinear (ψ i)
theorem deformMulSum_def (m : ℕ) {s : ℕ} (ψ : Fin (s + 1) → C2H k V) :
    deformMulSum m ψ = ∑ i : Fin (s + 1), ((hbar k m) ^ (i : ℕ)) • baseChangeBilinear (ψ i) := rfl

/-- Evaluation of `φ : Fin (s + 1) → C2YB k V` as $\sum_{i=0}^s \hbar^i \varphi_i$. -/
noncomputable def deformYBSum (m : ℕ) {s : ℕ} (φ : Fin (s + 1) → C2YB k V) :
    T2 (TruncSeries k m) (DeformMod k V m) →ₗ[TruncSeries k m]
      T2 (TruncSeries k m) (DeformMod k V m) :=
  ∑ i : Fin (s + 1), ((hbar k m) ^ (i : ℕ)) • baseChangeTensorEnd (φ i)
theorem deformYBSum_def (m : ℕ) {s : ℕ} (φ : Fin (s + 1) → C2YB k V) :
    deformYBSum m φ = ∑ i : Fin (s + 1), ((hbar k m) ^ (i : ℕ)) • baseChangeTensorEnd (φ i) := rfl

theorem deformMulSum_eq_base_add_hbar (m : ℕ) {s : ℕ} (ψ : Fin (s + 1) → C2H k V) :
    deformMulSum m ψ = baseChangeBilinear (ψ 0) +
      hbar k m • ∑ i : Fin s, ((hbar k m) ^ (i : ℕ)) • baseChangeBilinear (ψ i.succ) := by
  rw [deformMulSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Finset.smul_sum, smul_smul, pow_succ']

theorem deformYBSum_eq_base_add_hbar (m : ℕ) {s : ℕ} (φ : Fin (s + 1) → C2YB k V) :
    deformYBSum m φ = baseChangeTensorEnd (φ 0) +
      hbar k m • ∑ i : Fin s, ((hbar k m) ^ (i : ℕ)) • baseChangeTensorEnd (φ i.succ) := by
  rw [deformYBSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Finset.smul_sum, smul_smul, pow_succ']

private lemma sum_comp_sum {R A B C ι κ : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    (s : Finset ι) (t : Finset κ) (f : ι → (B →ₗ[R] C)) (g : κ → (A →ₗ[R] B)) :
    (∑ i ∈ s, f i) ∘ₗ (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, f i ∘ₗ g j := by
  ext x; simp [map_sum]

private lemma sum_comp_sum_comp_sum {R A B C D ι κ ν : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    (s : Finset ι) (t : Finset κ) (u : Finset ν)
    (f : ι → (C →ₗ[R] D)) (g : κ → (B →ₗ[R] C)) (h : ν → (A →ₗ[R] B)) :
    (∑ i ∈ s, f i) ∘ₗ (∑ j ∈ t, g j) ∘ₗ (∑ l ∈ u, h l) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, f i ∘ₗ g j ∘ₗ h l := by
  ext x; simp [map_sum]

private lemma leg12_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → (T2 R M →ₗ[R] T2 R M)) :
    leg12 (∑ i ∈ s, f i) = ∑ i ∈ s, leg12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma leg23_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → (T2 R M →ₗ[R] T2 R M)) :
    leg23 (∑ i ∈ s, f i) = ∑ i ∈ s, leg23 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mul12_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → (T2 R M →ₗ[R] M)) : mul12 (∑ i ∈ s, f i) = ∑ i ∈ s, mul12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mul23_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → (T2 R M →ₗ[R] M)) : mul23 (∑ i ∈ s, f i) = ∑ i ∈ s, mul23 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem deformMapCoeff_ybDefect (m : ℕ) {s : ℕ} (φ : Fin (s + 1) → C2YB k V) (r : Fin (m + 1)) :
    deformMapCoeff (deformT3Equiv k V m) (deformT3Equiv k V m) (ybDefect (deformYBSum m φ)) r =
      ∑ i : Fin (s + 1), ∑ j : Fin (s + 1), ∑ l : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) then
          (leg12 (φ i) ∘ₗ leg23 (φ j) ∘ₗ leg12 (φ l) -
            leg23 (φ i) ∘ₗ leg12 (φ j) ∘ₗ leg23 (φ l)) else 0 := by
  rw [ybDefect_def, deformYBSum, leg12_sum, leg23_sum, sum_comp_sum_comp_sum, sum_comp_sum_comp_sum,
    deformMapCoeff_sub, deformMapCoeff_sum, deformMapCoeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deformMapCoeff_sum, deformMapCoeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deformMapCoeff_sum, deformMapCoeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [leg12_smul, leg23_smul, leg12_deformBaseChange, leg23_deformBaseChange,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_add, deformBaseChange_comp,
    deformMapCoeff_hbar_pow_smul]
  have hexp : (l : ℕ) + (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) := by omega
  rw [hexp]; split_ifs
  · rfl
  · exact sub_zero 0

theorem deformMapCoeff_yiDefect (m : ℕ) {s : ℕ}
    (φ : Fin (s + 1) → C2YB k V) (ψ : Fin (s + 1) → C2H k V) (r : Fin (m + 1)) :
    deformMapCoeff (deformT3Equiv k V m) (deformT2Equiv k V m)
        (yiDefect (deformMulSum m ψ) (deformYBSum m φ)) r =
      (∑ i : Fin (s + 1), ∑ j : Fin (s + 1), ∑ l : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) then
          mul12 (ψ i) ∘ₗ leg23 (φ j) ∘ₗ leg12 (φ l) else 0) -
      (∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) then φ i ∘ₗ mul23 (ψ j) else 0) := by
  rw [yiDefect_def, deformMulSum, deformYBSum, mul12_sum, mul23_sum, leg12_sum, leg23_sum,
    sum_comp_sum_comp_sum, sum_comp_sum, deformMapCoeff_sub]
  congr 1
  · rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul12_smul, leg12_smul, leg23_smul, mul12_deformBaseChange,
      leg12_deformBaseChange, leg23_deformBaseChange, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, ← pow_add, deformBaseChange_comp,
      deformMapCoeff_hbar_pow_smul]
    have hexp : (l : ℕ) + (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) := by omega
    rw [hexp]
  · rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul23_smul, mul23_deformBaseChange, ← deformBaseChange_two_two_eq,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_add, deformBaseChange_comp,
      deformMapCoeff_hbar_pow_smul]
    rw [Nat.add_comm (j : ℕ) (i : ℕ)]

theorem deformMapCoeff_iyDefect (m : ℕ) {s : ℕ}
    (φ : Fin (s + 1) → C2YB k V) (ψ : Fin (s + 1) → C2H k V) (r : Fin (m + 1)) :
    deformMapCoeff (deformT3Equiv k V m) (deformT2Equiv k V m)
        (iyDefect (deformMulSum m ψ) (deformYBSum m φ)) r =
      (∑ i : Fin (s + 1), ∑ j : Fin (s + 1), ∑ l : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) then
          mul23 (ψ i) ∘ₗ leg12 (φ j) ∘ₗ leg23 (φ l) else 0) -
      (∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) then φ i ∘ₗ mul12 (ψ j) else 0) := by
  rw [iyDefect_def, deformMulSum, deformYBSum, mul12_sum, mul23_sum, leg12_sum, leg23_sum,
    sum_comp_sum_comp_sum, sum_comp_sum, deformMapCoeff_sub]
  congr 1
  · rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul23_smul, leg12_smul, leg23_smul, mul23_deformBaseChange,
      leg12_deformBaseChange, leg23_deformBaseChange, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, ← pow_add, deformBaseChange_comp,
      deformMapCoeff_hbar_pow_smul]
    have hexp : (l : ℕ) + (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) + (l : ℕ) := by omega
    rw [hexp]
  · rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deformMapCoeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul12_smul, mul12_deformBaseChange, ← deformBaseChange_two_two_eq,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_add, deformBaseChange_comp,
      deformMapCoeff_hbar_pow_smul]
    rw [Nat.add_comm (j : ℕ) (i : ℕ)]

theorem deformMapCoeff_assocDefect (m : ℕ) {s : ℕ} (ψ : Fin (s + 1) → C2H k V) (r : Fin (m + 1)) :
    deformMapCoeff (deformT3Equiv k V m) (deformT1Equiv k V m)
        (assocDefect (deformMulSum m ψ)) r =
      ∑ i : Fin (s + 1), ∑ j : Fin (s + 1),
        if (r : ℕ) = (i : ℕ) + (j : ℕ) then (ψ i ∘ₗ mul12 (ψ j) - ψ i ∘ₗ mul23 (ψ j)) else 0 := by
  rw [assocDefect_def, deformMulSum, mul12_sum, mul23_sum, sum_comp_sum, sum_comp_sum,
    deformMapCoeff_sub, deformMapCoeff_sum, deformMapCoeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deformMapCoeff_sum, deformMapCoeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul12_smul, mul23_smul, mul12_deformBaseChange, mul23_deformBaseChange]
  simp only [← deformBaseChange_two_one_eq, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← pow_add, deformBaseChange_comp, deformMapCoeff_hbar_pow_smul]
  rw [Nat.add_comm (j : ℕ) (i : ℕ)]; split_ifs
  · rfl
  · exact sub_zero 0

/-- Pairs $(p, q) \in \{0, \dots, n\}^2$ summing to $n + 1$, indexing degree-$(n+1)$ quadratic
products of lower-order terms. -/
def pairSumSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ (p.1 : ℕ) + (p.2 : ℕ) = n + 1
theorem pairSumSet_def (n : ℕ) :
    pairSumSet n = Finset.univ.filter fun p ↦ (p.1 : ℕ) + (p.2 : ℕ) = n + 1 := rfl
@[simp] theorem mem_pairSumSet {n : ℕ} {p : Fin (n + 1) × Fin (n + 1)} :
    p ∈ pairSumSet n ↔ (p.1 : ℕ) + (p.2 : ℕ) = n + 1 := by simp [pairSumSet]

theorem sum_fin_succ_pair_le {M : Type*} [AddCommMonoid M] {n d : ℕ} (hd : d ≤ n)
    (F : Fin (n + 2) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if d = (i : ℕ) + (j : ℕ) then F i j else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if d = (i : ℕ) + (j : ℕ) then F i.castSucc j.castSucc else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 2), if d = (Fin.last (n + 1) : ℕ) + (j : ℕ) then
      F (Fin.last (n + 1)) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with h0
    · simp [Fin.val_last] at h0; omega
    · rfl
  rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have htail : (if d = (i.castSucc : ℕ) + (Fin.last (n + 1) : ℕ) then
      F i.castSucc (Fin.last (n + 1)) else 0) = 0 := by
    split_ifs with h0
    · simp [Fin.val_castSucc, Fin.val_last] at h0; omega
    · rfl
  rw [htail, add_zero]; simp [Fin.val_castSucc]

theorem sum_fin_succ_pair_eq {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : Fin (n + 2) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if n + 1 = (i : ℕ) + (j : ℕ) then F i j else 0) =
      (∑ p ∈ pairSumSet n, F p.1.castSucc p.2.castSucc) +
        F 0 (Fin.last (n + 1)) + F (Fin.last (n + 1)) 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 2), if n + 1 = (Fin.last (n + 1) : ℕ) + (j : ℕ) then
      F (Fin.last (n + 1)) j else 0) = F (Fin.last (n + 1)) 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [Fin.val_last]
    · intro j _ hj; split_ifs with h0
      · exfalso; apply hj; ext; simp [Fin.val_last] at h0; omega
      · rfl
    · simp
  have hinit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 2),
      if n + 1 = (i.castSucc : ℕ) + (j : ℕ) then F i.castSucc j else 0) =
      (∑ p ∈ pairSumSet n, F p.1.castSucc p.2.castSucc) + F 0 (Fin.last (n + 1)) := by
    have hsplit : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 2), if n + 1 = (i.castSucc : ℕ) + (j : ℕ) then F i.castSucc j else 0) =
          (∑ j : Fin (n + 1),
            if n + 1 = (i : ℕ) + (j : ℕ) then F i.castSucc j.castSucc else 0) +
            if i = 0 then F 0 (Fin.last (n + 1)) else 0 := fun i ↦ by
      rw [Fin.sum_univ_castSucc]; congr 1
      by_cases hi : i = 0
      · subst hi; simp [Fin.val_last, Fin.castSucc_zero]
      · split_ifs with h0
        · exfalso; apply hi; ext; simp [Fin.val_castSucc, Fin.val_last] at h0; omega
        · rfl
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    · rw [pairSumSet, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; simp [eq_comm]
    · simp
  rw [hlast, hinit, add_assoc]

end SeriesDefectExpansion

end DeformTensorBridge

section Proposition61AndThirdCohomology

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

private lemma firstOrder_assocDefect {μ : T2 k V →ₗ[k] V} (hAssoc : IsAssociativeMul μ)
    (ψ : C2H k V) : assocDefect (deformMulSum 1 ![μ, ψ]) =
      (hbar k 1 ^ 1) • deformBaseChange (deformT3Equiv k V 1) (deformT1Equiv k V 1) (d2H μ ψ) := by
  apply deformMap_ext (deformT3Equiv k V 1) (deformT1Equiv k V 1); intro r
  rw [deformMapCoeff_assocDefect, deformMapCoeff_hbar_pow_smul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  fin_cases r
  · simpa [assocDefect_def] using (assocDefect_eq_zero_iff μ).mpr hAssoc
  · simp only [Nat.reduceAdd, ↓reduceIte, d2H_def]; ext t; simp; abel

private lemma firstOrder_ybDefect {R : T2 k V →ₗ[k] T2 k V} (hYB : IsYangBaxter R)
    (φ : C2YB k V) : ybDefect (deformYBSum 1 ![R, φ]) =
      (hbar k 1 ^ 1) • deformBaseChange (deformT3Equiv k V 1) (deformT3Equiv k V 1) (d2YB R φ) := by
  apply deformMap_ext (deformT3Equiv k V 1) (deformT3Equiv k V 1); intro r
  rw [deformMapCoeff_ybDefect, deformMapCoeff_hbar_pow_smul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  fin_cases r
  · simpa [ybDefect_def] using (ybDefect_eq_zero_iff R).mpr hYB
  · simp only [Nat.reduceAdd, ↓reduceIte, d2YB_def]; ext t; simp; abel

private lemma firstOrder_yiDefect {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hYI : IsYICond μ R) (c : YBHTwoCochain k V) :
    yiDefect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb]) =
      (hbar k 1 ^ 1) •
        deformBaseChange (deformT3Equiv k V 1) (deformT2Equiv k V 1) (d2YI μ R c) := by
  apply deformMap_ext (deformT3Equiv k V 1) (deformT2Equiv k V 1); intro r
  rw [deformMapCoeff_yiDefect, deformMapCoeff_hbar_pow_smul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  fin_cases r
  · simpa [yiDefect_def] using (yiDefect_eq_zero_iff μ R).mpr hYI
  · simp only [Nat.reduceAdd, ↓reduceIte, d2YI_def]; ext t; simp; abel

private lemma firstOrder_iyDefect {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hIY : IsIYCond μ R) (c : YBHTwoCochain k V) :
    iyDefect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb]) =
      (hbar k 1 ^ 1) •
        deformBaseChange (deformT3Equiv k V 1) (deformT2Equiv k V 1) (d2IY μ R c) := by
  apply deformMap_ext (deformT3Equiv k V 1) (deformT2Equiv k V 1); intro r
  rw [deformMapCoeff_iyDefect, deformMapCoeff_hbar_pow_smul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  fin_cases r
  · simpa [iyDefect_def] using (iyDefect_eq_zero_iff μ R).mpr hIY
  · simp only [Nat.reduceAdd, ↓reduceIte, d2IY_def]; ext t; simp; abel

/-- Cochain complex identity $\delta^3_{\mathrm{H}} \circ \delta^2_{\mathrm{H}} = 0$ for any
associative multiplication $\mu$. -/
theorem d3H_comp_d2H {μ : T2 k V →ₗ[k] V} (hAssoc : IsAssociativeMul μ) :
    d3HLinear μ ∘ₗ d2H μ = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d3HLinear_apply, LinearMap.zero_apply]
  have h0 := d3H_assocDefect (deformMulSum 1 ![μ, ψ])
  rw [firstOrder_assocDefect hAssoc ψ, d3H_smul, deformMulSum_eq_base_add_hbar,
    Matrix.cons_val_zero, hbar_pow_smul_d3H_eq] at h0
  simpa using congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT1Equiv k V 1) F 1) h0

/-- Cochain complex identity $\delta^3_{\mathrm{YB}} \circ \delta^2_{\mathrm{YB}} = 0$ for any
Yang–Baxter operator $R$. -/
theorem d3YB_comp_d2YB {R : T2 k V →ₗ[k] T2 k V} (hYB : IsYangBaxter R) :
    d3YBLinear R ∘ₗ d2YB R = 0 := by
  refine LinearMap.ext fun φ ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d3YBLinear_apply, LinearMap.zero_apply]
  have h0 := d3YB_ybDefect (deformYBSum 1 ![R, φ])
  rw [firstOrder_ybDefect hYB φ, d3YB_smul, deformYBSum_eq_base_add_hbar,
    Matrix.cons_val_zero, hbar_pow_smul_d3YB_eq] at h0
  simpa using congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT4Equiv k V 1) F 1) h0

/-- **Proposition 6.1** ($\mathrm{YI}$ part): $\delta^3_{\mathrm{YI}} \circ \delta^2_{\mathrm{YBH}}
= 0$ for any braided-compatible pair $(\mu, R)$. -/
theorem d3YI_comp_d2YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) : d3YI μ R ∘ₗ d2YBH μ R = 0 := by
  refine LinearMap.ext fun c ↦ YIFourCochain.ext ?_ ?_ ?_
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3YI_yi1, d2YBH_yb, d2YBH_yi,
      LinearMap.zero_apply, YIFourCochain.zero_yi1]
    have h0 := d3YI1_defect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb])
    rw [firstOrder_ybDefect hYB c.yb, firstOrder_yiDefect hYI c, d3YI1_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hbar_pow_smul_d3YI1_eq] at h0
    simpa using congr_arg
      (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT3Equiv k V 1) F 1) h0
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3YI_yi2, d2YBH_yi, d2YBH_iy,
      LinearMap.zero_apply, YIFourCochain.zero_yi2]
    have h0 := d3YI2_defect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb])
    rw [firstOrder_yiDefect hYI c, firstOrder_iyDefect hIY c, d3YI2_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hbar_pow_smul_d3YI2_eq] at h0
    simpa using congr_arg
      (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT2Equiv k V 1) F 1) h0
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3YI_yi3, d2YBH_yi, d2YBH_mul,
      LinearMap.zero_apply, YIFourCochain.zero_yi3]
    have h0 := d3YI3_defect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb])
    rw [firstOrder_yiDefect hYI c, firstOrder_assocDefect hAssoc c.mul, d3YI3_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hbar_pow_smul_d3YI3_eq] at h0
    simpa using congr_arg
      (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT2Equiv k V 1) F 1) h0

/-- **Proposition 6.1** ($\mathrm{IY}$ part): $\delta^3_{\mathrm{IY}} \circ \delta^2_{\mathrm{YBH}}
= 0$ for any braided-compatible pair $(\mu, R)$. -/
theorem d3IY_comp_d2YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) : d3IY μ R ∘ₗ d2YBH μ R = 0 := by
  refine LinearMap.ext fun c ↦ IYFourCochain.ext ?_ ?_ ?_
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3IY_iy1, d2YBH_yb, d2YBH_iy,
      LinearMap.zero_apply, IYFourCochain.zero_iy1]
    have h0 := d3IY1_defect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb])
    rw [firstOrder_ybDefect hYB c.yb, firstOrder_iyDefect hIY c, d3IY1_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hbar_pow_smul_d3IY1_eq] at h0
    simpa using congr_arg
      (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT3Equiv k V 1) F 1) h0
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3IY_iy2, d2YBH_yi, d2YBH_iy,
      LinearMap.zero_apply, IYFourCochain.zero_iy2, d3IY2_def, neg_eq_zero]
    simpa using congr_arg YIFourCochain.yi2
      (LinearMap.congr_fun (d3YI_comp_d2YBH hAssoc hYB hYI hIY) c)
  · simp only [LinearMap.coe_comp, Function.comp_apply, d3IY_iy3, d2YBH_iy, d2YBH_mul,
      LinearMap.zero_apply, IYFourCochain.zero_iy3]
    have h0 := d3IY3_defect (deformMulSum 1 ![μ, c.mul]) (deformYBSum 1 ![R, c.yb])
    rw [firstOrder_iyDefect hIY c, firstOrder_assocDefect hAssoc c.mul, d3IY3_smul,
      deformMulSum_eq_base_add_hbar, deformYBSum_eq_base_add_hbar,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hbar_pow_smul_d3IY3_eq] at h0
    simpa using congr_arg
      (fun F ↦ deformMapCoeff (deformT4Equiv k V 1) (deformT2Equiv k V 1) F 1) h0

/-- **Proposition 6.1** (full Yang–Baxter Hochschild complex):
$\delta^3_{\mathrm{YBH}} \circ \delta^2_{\mathrm{YBH}} = 0$ for any compatible pair $(\mu, R)$. -/
theorem d3YBH_comp_d2YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) : d3YBH μ R ∘ₗ d2YBH μ R = 0 := by
  refine LinearMap.ext fun c ↦ YBHFourCochain.ext ?_ ?_ ?_ ?_
  · exact LinearMap.congr_fun (d3YB_comp_d2YB hYB) c.yb
  · exact LinearMap.congr_fun (d3YI_comp_d2YBH hAssoc hYB hYI hIY) c
  · exact LinearMap.congr_fun (d3IY_comp_d2YBH hAssoc hYB hYI hIY) c
  · exact LinearMap.congr_fun (d3H_comp_d2H hAssoc) c.mul

/-- **Proposition 6.1** for a braided algebra $(V, \mu, R)$:
$\delta^3_{\mathrm{YBH}} \circ \delta^2_{\mathrm{YBH}} = 0$. -/
theorem BraidedAlgebra.d3YBH_comp_d2YBH (V_alg : BraidedAlgebra k V) :
    d3YBH V_alg.mul V_alg.yb ∘ₗ d2YBH V_alg.mul V_alg.yb = 0 :=
  Papers.arxiv_2305_04173.d3YBH_comp_d2YBH
    ((isAssociativeMul_iff V_alg.mul).mpr V_alg.mul_assoc)
    ((isYangBaxter_iff V_alg.yb).mpr V_alg.yb_eq)
    ((isYICond_iff V_alg.mul V_alg.yb).mpr V_alg.yi_cond)
    ((isIYCond_iff V_alg.mul V_alg.yb).mpr V_alg.iy_cond)

/-- Predicate asserting that $\gamma : V^{\otimes 3} \to_k V$ is a Hochschild $3$-cocycle. -/
def IsHochschildThreeCocycle (μ : T2 k V →ₗ[k] V) (γ : C3H k V) : Prop := d3H μ γ = 0
theorem isHochschildThreeCocycle_def (μ : T2 k V →ₗ[k] V) (γ : C3H k V) :
    IsHochschildThreeCocycle μ γ ↔ d3H μ γ = 0 := Iff.rfl
@[grind =] theorem isHochschildThreeCocycle_iff (μ : T2 k V →ₗ[k] V) (γ : C3H k V) :
    IsHochschildThreeCocycle μ γ ↔ d3H μ γ = 0 := Iff.rfl

/-- Submodule of Hochschild $3$-cocycles $Z^3_{\mathrm{H}}(V, V) = \ker \delta^3_{\mathrm{H}}$. -/
def hochschildThreeCocycles (μ : T2 k V →ₗ[k] V) : Submodule k (C3H k V) :=
  LinearMap.ker (d3HLinear μ)
@[simp] theorem mem_hochschildThreeCocycles_iff (μ : T2 k V →ₗ[k] V) (γ : C3H k V) :
    γ ∈ hochschildThreeCocycles μ ↔ IsHochschildThreeCocycle μ γ := Iff.rfl

/-- Submodule of Hochschild $3$-coboundaries
$B^3_{\mathrm{H}}(V, V) = \mathrm{im}\,\delta^2_{\mathrm{H}}$. -/
def hochschildThreeCoboundaries (μ : T2 k V →ₗ[k] V) : Submodule k (C3H k V) :=
  LinearMap.range (d2H μ)
@[simp] theorem mem_hochschildThreeCoboundaries_iff (μ : T2 k V →ₗ[k] V) (γ : C3H k V) :
    γ ∈ hochschildThreeCoboundaries μ ↔ ∃ ψ : C2H k V, d2H μ ψ = γ := Iff.rfl
theorem hochschildThreeCoboundaries_le {μ : T2 k V →ₗ[k] V} (hAssoc : IsAssociativeMul μ) :
    hochschildThreeCoboundaries μ ≤ hochschildThreeCocycles μ := by
  rintro _ ⟨ψ, rfl⟩; exact LinearMap.congr_fun (d3H_comp_d2H hAssoc) ψ

/-- Third Hochschild cohomology group $H^3_{\mathrm{H}}(V, V)$. -/
abbrev HochschildH3 (μ : T2 k V →ₗ[k] V) :=
  hochschildThreeCocycles μ ⧸
    (hochschildThreeCoboundaries μ).comap (hochschildThreeCocycles μ).subtype

/-- Predicate asserting that $\beta : V^{\otimes 3} \to_k V^{\otimes 3}$ is a Yang–Baxter
$3$-cocycle. -/
def IsYBThreeCocycle (R : T2 k V →ₗ[k] T2 k V) (β : C3YB k V) : Prop := d3YB R β = 0

/-- Submodule of Yang–Baxter $3$-cocycles
$Z^3_{\mathrm{YB}}(V, V) = \ker \delta^3_{\mathrm{YB}}$. -/
def ybThreeCocycles (R : T2 k V →ₗ[k] T2 k V) : Submodule k (C3YB k V) :=
  LinearMap.ker (d3YBLinear R)

/-- Submodule of Yang–Baxter $3$-coboundaries
$B^3_{\mathrm{YB}}(V, V) = \mathrm{im}\,\delta^2_{\mathrm{YB}}$. -/
def ybThreeCoboundaries (R : T2 k V →ₗ[k] T2 k V) : Submodule k (C3YB k V) :=
  LinearMap.range (d2YB R)
theorem ybThreeCoboundaries_le {R : T2 k V →ₗ[k] T2 k V} (hYB : IsYangBaxter R) :
    ybThreeCoboundaries R ≤ ybThreeCocycles R := by
  rintro _ ⟨φ, rfl⟩; exact LinearMap.congr_fun (d3YB_comp_d2YB hYB) φ

/-- Third Yang–Baxter cohomology group $H^3_{\mathrm{YB}}(V, V)$. -/
abbrev YBH3 (R : T2 k V →ₗ[k] T2 k V) :=
  ybThreeCocycles R ⧸ (ybThreeCoboundaries R).comap (ybThreeCocycles R).subtype

/-- Predicate asserting that $w \in C^3_{\mathrm{YBH}}(V, V)$ is a $3$-cocycle. -/
def IsYBHThreeCocycle (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : YBHThreeCochain k V) : Prop := d3YBH μ R w = 0
theorem isYBHThreeCocycle_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : YBHThreeCochain k V) : IsYBHThreeCocycle μ R w ↔ d3YBH μ R w = 0 := Iff.rfl
@[grind =] theorem isYBHThreeCocycle_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : YBHThreeCochain k V) : IsYBHThreeCocycle μ R w ↔ d3YBH μ R w = 0 := Iff.rfl

/-- Submodule of Yang–Baxter Hochschild $3$-cocycles $Z^3_{\mathrm{YBH}}(V, V)$. -/
def ybhThreeCocycles (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (YBHThreeCochain k V) := LinearMap.ker (d3YBH μ R)
theorem ybhThreeCocycles_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhThreeCocycles μ R = LinearMap.ker (d3YBH μ R) := rfl
@[simp] theorem mem_ybhThreeCocycles_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : YBHThreeCochain k V) : w ∈ ybhThreeCocycles μ R ↔ IsYBHThreeCocycle μ R w := Iff.rfl

/-- Submodule of Yang–Baxter Hochschild $3$-coboundaries $B^3_{\mathrm{YBH}}(V, V)$. -/
def ybhThreeCoboundaries (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (YBHThreeCochain k V) := LinearMap.range (d2YBH μ R)
theorem ybhThreeCoboundaries_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhThreeCoboundaries μ R = LinearMap.range (d2YBH μ R) := rfl
@[simp] theorem mem_ybhThreeCoboundaries_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : YBHThreeCochain k V) :
    w ∈ ybhThreeCoboundaries μ R ↔ ∃ c : YBHTwoCochain k V, d2YBH μ R c = w := Iff.rfl

/-- Every Yang–Baxter Hochschild $3$-coboundary is a $3$-cocycle for a compatible pair
$(\mu, R)$. -/
theorem ybhThreeCoboundaries_le {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) :
    ybhThreeCoboundaries μ R ≤ ybhThreeCocycles μ R := by
  rintro _ ⟨c, rfl⟩; exact LinearMap.congr_fun (d3YBH_comp_d2YBH hAssoc hYB hYI hIY) c

/-- Every Yang–Baxter Hochschild $3$-coboundary is a $3$-cocycle for a braided algebra. -/
theorem BraidedAlgebra.ybhThreeCoboundaries_le (V_alg : BraidedAlgebra k V) :
    ybhThreeCoboundaries V_alg.mul V_alg.yb ≤ ybhThreeCocycles V_alg.mul V_alg.yb :=
  Papers.arxiv_2305_04173.ybhThreeCoboundaries_le
    ((isAssociativeMul_iff V_alg.mul).mpr V_alg.mul_assoc)
    ((isYangBaxter_iff V_alg.yb).mpr V_alg.yb_eq)
    ((isYICond_iff V_alg.mul V_alg.yb).mpr V_alg.yi_cond)
    ((isIYCond_iff V_alg.mul V_alg.yb).mpr V_alg.iy_cond)

/-- Submodule of Yang–Baxter Hochschild $3$-coboundaries viewed inside $3$-cocycles. -/
def ybhThreeCoboundariesSub (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (ybhThreeCocycles μ R) :=
  (ybhThreeCoboundaries μ R).comap (ybhThreeCocycles μ R).subtype
@[simp] theorem mem_ybhThreeCoboundariesSub_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (w : ybhThreeCocycles μ R) :
    w ∈ ybhThreeCoboundariesSub μ R ↔ ∃ c : YBHTwoCochain k V, d2YBH μ R c = w := Iff.rfl

/-- Third Yang–Baxter Hochschild cohomology group
$H^3_{\mathrm{YBH}}(V, V) = Z^3_{\mathrm{YBH}}(V, V) / B^3_{\mathrm{YBH}}(V, V)$. -/
abbrev H3YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :=
  ybhThreeCocycles μ R ⧸ ybhThreeCoboundariesSub μ R

/-- Cohomology class in $H^3_{\mathrm{YBH}}(V, V)$ of a Yang–Baxter Hochschild $3$-cocycle. -/
abbrev H3YBH.mk {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (w : ybhThreeCocycles μ R) : H3YBH μ R := Submodule.Quotient.mk w
theorem H3YBH.mk_eq_zero_iff {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (w : ybhThreeCocycles μ R) :
    H3YBH.mk w = 0 ↔ ∃ c : YBHTwoCochain k V, d2YBH μ R c = w := by
  rw [Submodule.Quotient.mk_eq_zero, mem_ybhThreeCoboundariesSub_iff]

end Proposition61AndThirdCohomology

section HochschildObstructions

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Quadratic Hochschild obstruction cochain
$\Theta_2(\psi_1) = \psi_1 \circ (\psi_1 \otimes \mathbb{1}) -
\psi_1 \circ (\mathbb{1} \otimes \psi_1)$ (Section 6.2). -/
def theta2H (ψ₁ : C2H k V) : C3H k V := ψ₁ ∘ₗ mul12 ψ₁ - ψ₁ ∘ₗ mul23 ψ₁
theorem theta2H_def (ψ₁ : C2H k V) : theta2H ψ₁ = ψ₁ ∘ₗ mul12 ψ₁ - ψ₁ ∘ₗ mul23 ψ₁ := rfl
@[simp] theorem theta2H_tmul (ψ₁ : C2H k V) (x y z : V) :
    theta2H ψ₁ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      ψ₁ (ψ₁ (x ⊗ₜ[k] y) ⊗ₜ[k] z) - ψ₁ (x ⊗ₜ[k] ψ₁ (y ⊗ₜ[k] z)) := rfl

/-- Higher-order Hochschild obstruction cochain $\Theta_{n+1}(\psi)$ (Section 6.2). -/
def thetaH (n : ℕ) (ψ : Fin (n + 1) → C2H k V) : C3H k V :=
  ∑ p ∈ pairSumSet n, (ψ p.1 ∘ₗ mul12 (ψ p.2) - ψ p.1 ∘ₗ mul23 (ψ p.2))
theorem thetaH_def (n : ℕ) (ψ : Fin (n + 1) → C2H k V) :
    thetaH n ψ = ∑ p ∈ pairSumSet n, (ψ p.1 ∘ₗ mul12 (ψ p.2) - ψ p.1 ∘ₗ mul23 (ψ p.2)) := rfl
@[simp] theorem thetaH_one (μ ψ₁ : C2H k V) : thetaH 1 ![μ, ψ₁] = theta2H ψ₁ := by
  have hp : pairSumSet 1 = {(1, 1)} := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [thetaH, hp, Finset.sum_singleton]; rfl

/-- Degree-$(n+1)$ associativity extension criterion for higher-order Hochschild deformations
(Section 6.2). -/
theorem isAssociativeMul_higherDeform_iff {n : ℕ} {ψ : Fin (n + 1) → C2H k V}
    (hAssoc : IsAssociativeMul (deformMulSum n ψ)) (ψ_next : C2H k V) :
    IsAssociativeMul (deformMulSum (n + 1) (Fin.lastCases ψ_next ψ)) ↔
      d2H (ψ 0) ψ_next + thetaH n ψ = 0 := by
  rw [← assocDefect_eq_zero_iff] at hAssoc ⊢
  rw [deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT1Equiv k V n)] at hAssoc
  rw [deformMap_eq_zero_iff (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1))]
  have hlow : ∀ r : Fin (n + 1),
      deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1))
        (assocDefect (deformMulSum (n + 1) (Fin.lastCases ψ_next ψ))) r.castSucc = 0 := fun r ↦ by
    rw [deformMapCoeff_assocDefect]; simp only [Fin.val_castSucc]
    rw [sum_fin_succ_pair_le (Nat.lt_succ_iff.mp r.2)]
    simpa [deformMapCoeff_assocDefect] using hAssoc r
  have htop : deformMapCoeff (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1))
      (assocDefect (deformMulSum (n + 1) (Fin.lastCases ψ_next ψ))) (Fin.last (n + 1)) =
      d2H (ψ 0) ψ_next + thetaH n ψ := by
    rw [deformMapCoeff_assocDefect]
    change (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        if n + 1 = (i : ℕ) + (j : ℕ) then _ else 0) = _
    rw [sum_fin_succ_pair_eq n]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    simp only [Fin.lastCases_castSucc, h0, Fin.lastCases_last, d2H_def, thetaH_def]; abel
  refine ⟨fun h ↦ by simpa [htop] using h (Fin.last (n + 1)), fun h r ↦ ?_⟩
  refine Fin.lastCases ?_ hlow r; rw [htop, h]

/-- Higher-order Gerstenhaber 3-cocycle theorem (Section 6.2): if $\sum_{i=0}^n \hbar^i \psi_i$ is
associative modulo $\hbar^{n+1}$, then $\delta^3_{\mathrm{H}}(\psi_0)(\Theta_{n+1}(\psi)) = 0$. -/
theorem d3H_thetaH {n : ℕ} {ψ : Fin (n + 1) → C2H k V}
    (hAssoc : IsAssociativeMul (deformMulSum n ψ)) : d3H (ψ 0) (thetaH n ψ) = 0 := by
  rw [← assocDefect_eq_zero_iff,
    deformMap_eq_zero_iff (deformT3Equiv k V n) (deformT1Equiv k V n)] at hAssoc
  have hdef : assocDefect (deformMulSum (n + 1) ψ) = (hbar k (n + 1) ^ (n + 1)) •
      deformBaseChange (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1)) (thetaH n ψ) := by
    apply deformMap_ext (deformT3Equiv k V (n + 1)) (deformT1Equiv k V (n + 1)); intro r
    rw [deformMapCoeff_assocDefect, deformMapCoeff_hbar_pow_smul]; refine Fin.lastCases ?_ ?_ r
    · simp only [Fin.val_last, ↓reduceIte, thetaH_def, pairSumSet, Finset.sum_filter,
        ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; simp [eq_comm]
    · intro i; simp only [Fin.val_castSucc, ne_of_lt i.2, ↓reduceIte]
      simpa [deformMapCoeff_assocDefect] using hAssoc i
  have h0 := d3H_assocDefect (deformMulSum (n + 1) ψ)
  rw [hdef, d3H_smul, deformMulSum_eq_base_add_hbar, hbar_pow_smul_d3H_eq] at h0
  simpa using congr_arg (fun F ↦ deformMapCoeff (deformT4Equiv k V (n + 1))
    (deformT1Equiv k V (n + 1)) F (Fin.last (n + 1))) h0

private lemma isAssociativeMul_deformMulSum_one {μ ψ₁ : C2H k V}
    (hμ : IsAssociativeMul μ) (hψ₁ : IsHochschildTwoCocycle μ ψ₁) :
    IsAssociativeMul (deformMulSum 1 ![μ, ψ₁]) := by
  rw [← assocDefect_eq_zero_iff, firstOrder_assocDefect hμ ψ₁, hψ₁,
    deformBaseChange_zero, smul_zero]

private lemma deformMulSum_two_eq (μ ψ₁ ψ₂ : C2H k V) :
    deformMulSum 2 (Fin.lastCases ψ₂ ![μ, ψ₁]) =
      baseChangeBilinear μ + hbar k 2 • baseChangeBilinear ψ₁ +
        (hbar k 2 ^ 2) • baseChangeBilinear ψ₂ := by
  rw [deformMulSum, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, Fin.val_two]; rfl

/-- **Lemma 6.2**: for an associative multiplication $\mu$ and a Hochschild
$2$-cocycle $\psi_1$, the quadratic deformation $\hat{\mu} = \mu + \hbar \psi_1 + \hbar^2 \psi_2$
on $V \otimes_k k[[\hbar]] / (\hbar^3)$ is associative if and only if
$\delta^2_{\mathrm{H}}(\psi_2) + \Theta_2(\psi_1) = 0$. -/
theorem isAssociativeMul_quadDeform_iff {μ : T2 k V →ₗ[k] V} {ψ₁ ψ₂ : C2H k V}
    (hμ : IsAssociativeMul μ) (hψ₁ : IsHochschildTwoCocycle μ ψ₁) :
    IsAssociativeMul
        ((baseChangeBilinear μ :
            T2 (TruncSeries k 2) (DeformMod k V 2) →ₗ[TruncSeries k 2] DeformMod k V 2) +
          hbar k 2 • baseChangeBilinear ψ₁ + (hbar k 2 ^ 2) • baseChangeBilinear ψ₂) ↔
      d2H μ ψ₂ + theta2H ψ₁ = 0 := by
  rw [← deformMulSum_two_eq,
    isAssociativeMul_higherDeform_iff (isAssociativeMul_deformMulSum_one hμ hψ₁) ψ₂,
    Matrix.cons_val_zero, thetaH_one]

/-- **Lemma 6.3** (`\label{lem:H3cocy}`, Gerstenhaber; diagrammatic proof in Appendix A): for an
associative multiplication $\mu$ and a Hochschild $2$-cocycle $\psi_1$,
$\delta^3_{\mathrm{H}}(\Theta_2(\psi_1)) = 0$. -/
theorem d3H_theta2H {μ : T2 k V →ₗ[k] V} {ψ₁ : C2H k V}
    (hμ : IsAssociativeMul μ) (hψ₁ : IsHochschildTwoCocycle μ ψ₁) :
    d3H μ (theta2H ψ₁) = 0 := by
  simpa [thetaH_one] using d3H_thetaH (isAssociativeMul_deformMulSum_one hμ hψ₁)

/-- Higher-order Hochschild integrability when $H^3_{\mathrm{H}}(V, V) = 0$. -/
theorem exists_higherHochschild_of_subsingleton_H3 {n : ℕ} {ψ : Fin (n + 1) → C2H k V}
    (hAssoc : IsAssociativeMul (deformMulSum n ψ)) [Subsingleton (HochschildH3 (ψ 0))] :
    ∃ ψ_next : C2H k V, IsAssociativeMul (deformMulSum (n + 1) (Fin.lastCases ψ_next ψ)) := by
  have hcoc : -thetaH n ψ ∈ hochschildThreeCocycles (ψ 0) := by
    rw [mem_hochschildThreeCocycles_iff, isHochschildThreeCocycle_def, d3H_neg,
      d3H_thetaH hAssoc, neg_zero]
  have hq : (Submodule.Quotient.mk ⟨-thetaH n ψ, hcoc⟩ : HochschildH3 (ψ 0)) = 0 :=
    Subsingleton.elim _ 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_hochschildThreeCoboundaries_iff] at hq
  obtain ⟨ψ_next, hψ⟩ := hq
  exact ⟨ψ_next, (isAssociativeMul_higherDeform_iff hAssoc ψ_next).mpr (by rw [hψ, neg_add_cancel])⟩

/-- Vanishing-$H^3_{\mathrm{H}}$ quadratic integrability (Section 6.2): if
$H^3_{\mathrm{H}}(V, V) = 0$, every Hochschild $2$-cocycle $\psi_1$ extends to an associative
quadratic deformation $\mu + \hbar \psi_1 + \hbar^2 \psi_2$. -/
theorem exists_quadHochschild_of_subsingleton_H3 {μ : T2 k V →ₗ[k] V}
    (hμ : IsAssociativeMul μ) [hsub : Subsingleton (HochschildH3 μ)]
    {ψ₁ : C2H k V} (hψ₁ : IsHochschildTwoCocycle μ ψ₁) :
    ∃ ψ₂ : C2H k V, IsAssociativeMul
      ((baseChangeBilinear μ :
          T2 (TruncSeries k 2) (DeformMod k V 2) →ₗ[TruncSeries k 2] DeformMod k V 2) +
        hbar k 2 • baseChangeBilinear ψ₁ + (hbar k 2 ^ 2) • baseChangeBilinear ψ₂) := by
  have : Subsingleton (HochschildH3 ((![μ, ψ₁] : Fin 2 → C2H k V) 0)) := hsub
  obtain ⟨ψ₂, hψ₂⟩ :=
    exists_higherHochschild_of_subsingleton_H3 (isAssociativeMul_deformMulSum_one hμ hψ₁)
  exact ⟨ψ₂, by rwa [← deformMulSum_two_eq]⟩

end HochschildObstructions

end Papers.arxiv_2305_04173
