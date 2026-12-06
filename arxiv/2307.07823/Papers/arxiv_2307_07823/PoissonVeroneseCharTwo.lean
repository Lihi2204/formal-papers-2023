module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07823.PoissonAutomorphisms
import PaperLib.Algebra.Lie.FreeLieAlgebra
import Papers.arxiv_2307_07823.PoissonDerivations
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Characteristic-2 Counterexample to Unconditional Free Poisson Veronese Lifting

This module constructs an explicit counterexample showing that the hypothesis `(d : K) ≠ 0`
(`char K ∤ d`) cannot be omitted from Theorem 1 or Corollary 1 of
Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese
subalgebras of polynomial algebras and free Poisson algebras* (`arXiv:2307.07823v1`), where the
proof of equation (15) (`main.tex:530–543`) divides `{e_i^d, e_j^d}` by `d^2`:

- `exists_not_veronese_poissonAlgEquiv_extension_char_two`: over `K = AlgebraicClosure (ZMod 2)`
  (which is algebraically closed, hence closed under all `d`-th roots) with `σ = Fin 2` (`n = 2`)
  and `d = 2`, there exists a Poisson `K`-algebra automorphism `α` of the `2`-nd Veronese
  subalgebra `P_0` sending `{x_0, x_1} ↦ {x_0, x_1} + x_0 * x_1` that is not induced by any
  `2`-graded Poisson `K`-algebra automorphism of `FreePoissonAlgebra K (Fin 2)`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_07823

@[ext]
private structure TangentLieCharTwo (L : Type*) where
  val : L
  der : L

private instance instAddCommGroupTangentLieCharTwo {L : Type*} [AddCommGroup L] :
    AddCommGroup (TangentLieCharTwo L) where
  add x y := ⟨x.val + y.val, x.der + y.der⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.val, -x.der⟩
  sub x y := ⟨x.val - y.val, x.der - y.der⟩
  nsmul n x := ⟨n • x.val, n • x.der⟩; zsmul n x := ⟨n • x.val, n • x.der⟩
  add_assoc _ _ _ := TangentLieCharTwo.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TangentLieCharTwo.ext (zero_add _) (zero_add _)
  add_zero _ := TangentLieCharTwo.ext (add_zero _) (add_zero _)
  add_comm _ _ := TangentLieCharTwo.ext (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := TangentLieCharTwo.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := TangentLieCharTwo.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TangentLieCharTwo.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := TangentLieCharTwo.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := TangentLieCharTwo.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TangentLieCharTwo.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TangentLieCharTwo.ext (neg_add_cancel _) (neg_add_cancel _)

private instance instModuleTangentLieCharTwo {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] : Module R (TangentLieCharTwo L) where
  smul r x := ⟨r • x.val, r • x.der⟩
  one_smul _ := TangentLieCharTwo.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := TangentLieCharTwo.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := TangentLieCharTwo.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := TangentLieCharTwo.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := TangentLieCharTwo.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := TangentLieCharTwo.ext (zero_smul R _) (zero_smul R _)

private instance instLieRingTangentLieCharTwo {L : Type*} [LieRing L] :
    LieRing (TangentLieCharTwo L) where
  bracket x y := ⟨⁅x.val, y.val⁆, ⁅x.val, y.der⁆ + ⁅x.der, y.val⁆⟩
  add_lie x y z := by
    ext <;> [exact add_lie x.val y.val z.val;
      (change ⁅x.val + y.val, z.der⁆ + ⁅x.der + y.der, z.val⁆ =
          (⁅x.val, z.der⁆ + ⁅x.der, z.val⁆) + (⁅y.val, z.der⁆ + ⁅y.der, z.val⁆)
       rw [add_lie, add_lie]; abel)]
  lie_add x y z := by
    ext <;> [exact lie_add x.val y.val z.val;
      (change ⁅x.val, y.der + z.der⁆ + ⁅x.der, y.val + z.val⁆ =
          (⁅x.val, y.der⁆ + ⁅x.der, y.val⁆) + (⁅x.val, z.der⁆ + ⁅x.der, z.val⁆)
       rw [lie_add, lie_add]; abel)]
  lie_self x := by
    ext <;> [exact lie_self x.val;
      (change ⁅x.val, x.der⁆ + ⁅x.der, x.val⁆ = 0; rw [← lie_skew x.val x.der, neg_add_cancel])]
  leibniz_lie x y z := by
    ext <;> [exact leibniz_lie x.val y.val z.val;
      (change ⁅x.val, ⁅y.val, z.der⁆ + ⁅y.der, z.val⁆⁆ + ⁅x.der, ⁅y.val, z.val⁆⁆ =
          (⁅⁅x.val, y.val⁆, z.der⁆ + ⁅⁅x.val, y.der⁆ + ⁅x.der, y.val⁆, z.val⁆) +
            (⁅y.val, ⁅x.val, z.der⁆ + ⁅x.der, z.val⁆⁆ + ⁅y.der, ⁅x.val, z.val⁆⁆)
       simp only [lie_add, add_lie]
       rw [leibniz_lie x.val y.val z.der, leibniz_lie x.val y.der z.val,
         leibniz_lie x.der y.val z.val]; abel)]

private instance instLieAlgebraTangentLieCharTwo {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieAlgebra R (TangentLieCharTwo L) where
  lie_smul r x y := by
    ext <;> [exact lie_smul r x.val y.val;
      (change ⁅x.val, r • y.der⁆ + ⁅x.der, r • y.val⁆ = r • (⁅x.val, y.der⁆ + ⁅x.der, y.val⁆)
       rw [lie_smul, lie_smul, smul_add])]

private lemma isPoissonDerivation_of_eq_on_generators_charTwo {R P : Type*} [CommRing R]
    [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (S : Derivation R P P) {s : Set P} (hs : Algebra.adjoin R s = ⊤)
    (hgen : ∀ x ∈ s, ∀ y ∈ s, S (B x y) = B (S x) y + B x (S y)) :
    S.IsPoissonDerivation B := by
  let Δ : P → P → P := fun f g ↦ S (B f g) - B (S f) g - B f (S g)
  have hΔ_right : ∀ x ∈ s, ∀ g : P, Δ x g = 0 := fun x hx g ↦ by
    induction (hs ▸ Algebra.mem_top : g ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
    | mem y hy => simp only [Δ, hgen x hx y hy, sub_sub, add_comm, sub_self]
    | algebraMap r =>
      simp only [Δ, hB.apply_algebraMap_right, S.map_algebraMap, map_zero, sub_self]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hadd : Δ x (g₁ + g₂) = Δ x g₁ + Δ x g₂ := by simp only [Δ, map_add]; ring
      rw [hadd, ih₁, ih₂, add_zero]
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have hmul : Δ x (g₁ * g₂) = g₁ * Δ x g₂ + g₂ * Δ x g₁ := by
        simp only [Δ, hB.leibniz_right, map_add, S.leibniz, smul_eq_mul]; ring
      rw [hmul, ih₁, ih₂, mul_zero, mul_zero, add_zero]
  rw [Derivation.isPoissonDerivation_iff]
  intro f g
  have hΔ_left : Δ f g = 0 := by
    induction (hs ▸ Algebra.mem_top : f ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
    | mem x hx => exact hΔ_right x hx g
    | algebraMap r =>
      simp only [Δ, hB.apply_algebraMap_left, S.map_algebraMap, map_zero, LinearMap.zero_apply,
        sub_self]
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      have hadd : Δ (f₁ + f₂) g = Δ f₁ g + Δ f₂ g := by
        simp only [Δ, map_add, LinearMap.add_apply]; ring
      rw [hadd, ih₁, ih₂, add_zero]
    | mul f₁ f₂ _ _ ih₁ ih₂ =>
      have hmul : Δ (f₁ * f₂) g = f₁ * Δ f₂ g + f₂ * Δ f₁ g := by
        simp only [Δ, hB.leibniz_left, map_add, LinearMap.add_apply, S.leibniz, smul_eq_mul]; ring
      rw [hmul, ih₁, ih₂, mul_zero, mul_zero, add_zero]
  exact sub_eq_zero.mp (by simpa only [Δ, sub_sub] using hΔ_left)

private lemma charTwo_add_self {K : Type*} [Field K] [CharP K 2]
    (u : FreePoissonAlgebra K (Fin 2)) : u + u = 0 := by
  have h2 : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul K, h2, zero_smul]

private lemma charTwo_sub_eq_add {K : Type*} [Field K] [CharP K 2]
    (u v : FreePoissonAlgebra K (Fin 2)) : u - v = u + v := by
  rw [sub_eq_add_neg]
  exact congrArg (u + ·) (add_right_cancel (by rw [neg_add_cancel, charTwo_add_self v]))

private lemma charTwo_gen_closed {K : Type*} [Field K]
    (S : Submodule K (FreePoissonAlgebra K (Fin 2)))
    (h1 : (1 : FreePoissonAlgebra K (Fin 2)) ∈ S)
    (hof : ∀ i : Fin 2, FreePoissonAlgebra.of K i ∈ S)
    (hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S)
    (hbr_cl : ∀ u ∈ S, ∀ v ∈ S, FreePoissonAlgebra.bracket K (Fin 2) u v ∈ S)
    (u : FreePoissonAlgebra K (Fin 2)) : u ∈ S := by
  have hword : ∀ w : FreeMagma (Fin 2),
      SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2)) (TauCeti.FreeLieAlgebra.word K w) ∈ S := by
    intro w
    induction w with
    | ih1 i =>
      rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def]
      exact hof i
    | ih2 a b iha ihb =>
      rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
      exact hbr_cl _ iha _ ihb
  have hlie : ∀ x : FreeLieAlgebra K (Fin 2),
      SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2)) x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span K (Set.range (TauCeti.FreeLieAlgebra.word K :
        FreeMagma (Fin 2) → FreeLieAlgebra K (Fin 2))) := by
      rw [TauCeti.FreeLieAlgebra.span_range_word]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨w, rfl⟩; exact hword w
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
  induction u using SymmetricAlgebra.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem c h1
  | ι x => exact hlie x
  | add u v hu hv => exact S.add_mem hu hv
  | mul u v hu hv => exact hmul u hu v hv

private noncomputable def charTwoD₁ (K : Type*) [Field K] :
    FreePoissonAlgebra K (Fin 2) →ₗ[K] FreePoissonAlgebra K (Fin 2) :=
  let M := FreePoissonAlgebra.modSubmodule K (Fin 2) 2
  (M 1).subtype.comp ((DirectSum.component K (ZMod 2) (fun r ↦ M r) 1).comp
    (DirectSum.decomposeLinearEquiv M).toLinearMap)

private lemma charTwoD₁_mem {K : Type*} [Field K] (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 1 :=
  (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K (Fin 2) 2) u 1).2

private lemma charTwoD₁_of_mem0 {K : Type*} [Field K] {u : FreePoissonAlgebra K (Fin 2)}
    (hu : u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 0) : charTwoD₁ K u = 0 :=
  DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K (Fin 2) 2) hu
    (by decide : (0 : ZMod 2) ≠ 1)

private lemma charTwoD₁_of_mem1 {K : Type*} [Field K] {u : FreePoissonAlgebra K (Fin 2)}
    (hu : u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 1) : charTwoD₁ K u = u :=
  DirectSum.decompose_of_mem_same (FreePoissonAlgebra.modSubmodule K (Fin 2) 2) hu

private lemma charTwoD₁_idem {K : Type*} [Field K] (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K (charTwoD₁ K u) = charTwoD₁ K u :=
  charTwoD₁_of_mem1 (charTwoD₁_mem u)

private lemma charTwo_decomp2 {K : Type*} [Field K] (u : FreePoissonAlgebra K (Fin 2)) :
    u = (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K (Fin 2) 2) u 0 :
      FreePoissonAlgebra K (Fin 2)) + charTwoD₁ K u := by
  classical
  let M := FreePoissonAlgebra.modSubmodule K (Fin 2) 2
  have hsum := (DirectSum.sum_support_decompose M u).symm
  have hsub : (DirectSum.decompose M u).support ⊆ ({0, 1} : Finset (ZMod 2)) := by
    intro r _
    fin_cases r
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.sum_subset hsub (fun r _ hr ↦ by
        simp only [DFinsupp.notMem_support_iff.mp hr, ZeroMemClass.coe_zero]),
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
  exact hsum

private lemma charTwoD₁_mul {K : Type*} [Field K] [CharP K 2]
    (u v : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K (u * v) = charTwoD₁ K u * v + u * charTwoD₁ K v := by
  let M := FreePoissonAlgebra.modSubmodule K (Fin 2) 2
  let u₀ : FreePoissonAlgebra K (Fin 2) := DirectSum.decompose M u 0
  let v₀ : FreePoissonAlgebra K (Fin 2) := DirectSum.decompose M v 0
  have hu₀ : u₀ ∈ M 0 := (DirectSum.decompose M u 0).2
  have hv₀ : v₀ ∈ M 0 := (DirectSum.decompose M v 0).2
  have hu_eq : u = u₀ + charTwoD₁ K u := charTwo_decomp2 u
  have hv_eq : v = v₀ + charTwoD₁ K v := charTwo_decomp2 v
  have huv_eq : u * v = (u₀ * v₀ + charTwoD₁ K u * charTwoD₁ K v) +
      (u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀) := by
    calc u * v = (u₀ + charTwoD₁ K u) * (v₀ + charTwoD₁ K v) := by rw [← hu_eq, ← hv_eq]
      _ = (u₀ * v₀ + charTwoD₁ K u * charTwoD₁ K v) +
            (u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀) := by ring
  have heven : u₀ * v₀ + charTwoD₁ K u * charTwoD₁ K v ∈ M 0 :=
    Submodule.add_mem _ (by simpa only [add_zero] using SetLike.mul_mem_graded hu₀ hv₀)
      (by simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
        SetLike.mul_mem_graded (charTwoD₁_mem u) (charTwoD₁_mem v))
  have hodd : u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀ ∈ M 1 :=
    Submodule.add_mem _
      (by simpa only [zero_add] using SetLike.mul_mem_graded hu₀ (charTwoD₁_mem v))
      (by simpa only [add_zero] using SetLike.mul_mem_graded (charTwoD₁_mem u) hv₀)
  have hrhs : charTwoD₁ K u * v + u * charTwoD₁ K v = u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀ := by
    calc charTwoD₁ K u * v + u * charTwoD₁ K v
        = charTwoD₁ K u * (v₀ + charTwoD₁ K v) + (u₀ + charTwoD₁ K u) * charTwoD₁ K v := by
            rw [← hu_eq, ← hv_eq]
      _ = (u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀) +
            (charTwoD₁ K u * charTwoD₁ K v + charTwoD₁ K u * charTwoD₁ K v) := by ring
      _ = u₀ * charTwoD₁ K v + charTwoD₁ K u * v₀ := by rw [charTwo_add_self, add_zero]
  rw [huv_eq, map_add, charTwoD₁_of_mem0 heven, zero_add, charTwoD₁_of_mem1 hodd, hrhs]

private lemma charTwoD₁_bracket {K : Type*} [Field K] [CharP K 2]
    (u v : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K (FreePoissonAlgebra.bracket K (Fin 2) u v) =
      FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v +
        FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₁ K v) := by
  let M := FreePoissonAlgebra.modSubmodule K (Fin 2) 2
  let u₀ : FreePoissonAlgebra K (Fin 2) := DirectSum.decompose M u 0
  let v₀ : FreePoissonAlgebra K (Fin 2) := DirectSum.decompose M v 0
  have hu₀ : u₀ ∈ M 0 := (DirectSum.decompose M u 0).2
  have hv₀ : v₀ ∈ M 0 := (DirectSum.decompose M v 0).2
  have hu_eq : u = u₀ + charTwoD₁ K u := charTwo_decomp2 u
  have hv_eq : v = v₀ + charTwoD₁ K v := charTwo_decomp2 v
  have hlhs : FreePoissonAlgebra.bracket K (Fin 2) u v =
      (FreePoissonAlgebra.bracket K (Fin 2) u₀ v₀ +
        FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v)) +
      (FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
        FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀) := by
    calc FreePoissonAlgebra.bracket K (Fin 2) u v
        = FreePoissonAlgebra.bracket K (Fin 2) (u₀ + charTwoD₁ K u) (v₀ + charTwoD₁ K v) := by
            rw [← hu_eq, ← hv_eq]
      _ = (FreePoissonAlgebra.bracket K (Fin 2) u₀ v₀ +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v)) +
          (FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀) := by
            simp only [map_add, LinearMap.add_apply]; abel
  have heven : FreePoissonAlgebra.bracket K (Fin 2) u₀ v₀ +
      FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v) ∈ M 0 :=
    Submodule.add_mem _
      (by simpa only [add_zero] using FreePoissonAlgebra.bracket_mem_modSubmodule hu₀ hv₀)
      (by simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
        FreePoissonAlgebra.bracket_mem_modSubmodule (charTwoD₁_mem u) (charTwoD₁_mem v))
  have hodd : FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
      FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀ ∈ M 1 :=
    Submodule.add_mem _
      (by simpa only [zero_add] using
        FreePoissonAlgebra.bracket_mem_modSubmodule hu₀ (charTwoD₁_mem v))
      (by simpa only [add_zero] using
        FreePoissonAlgebra.bracket_mem_modSubmodule (charTwoD₁_mem u) hv₀)
  have hrhs : FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v +
      FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₁ K v) =
      FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
        FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀ := by
    calc FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v +
          FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₁ K v)
        = FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (v₀ + charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (u₀ + charTwoD₁ K u) (charTwoD₁ K v) := by
            rw [← hu_eq, ← hv_eq]
      _ = (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀ +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v)) +
          (FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v)) := by
            simp only [map_add, LinearMap.add_apply]
      _ = (FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀) +
          (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) (charTwoD₁ K v)) := by abel
      _ = FreePoissonAlgebra.bracket K (Fin 2) u₀ (charTwoD₁ K v) +
            FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₁ K u) v₀ := by
          rw [charTwo_add_self, add_zero]
  rw [hlhs, map_add, charTwoD₁_of_mem0 heven, zero_add, charTwoD₁_of_mem1 hodd, hrhs]

private noncomputable def charTwoE₂LieHom (K : Type*) [Field K] :
    FreeLieAlgebra K (Fin 2) →ₗ⁅K⁆ TangentLieCharTwo (FreeLieAlgebra K (Fin 2)) :=
  FreeLieAlgebra.lift K fun
    | 0 => ⟨FreeLieAlgebra.of K 0, FreeLieAlgebra.of K 0⟩
    | 1 => ⟨FreeLieAlgebra.of K 1, 0⟩

private lemma charTwoE₂LieHom_val {K : Type*} [Field K] (x : FreeLieAlgebra K (Fin 2)) :
    (charTwoE₂LieHom K x).val = x := by
  let fst : TangentLieCharTwo (FreeLieAlgebra K (Fin 2)) →ₗ⁅K⁆ FreeLieAlgebra K (Fin 2) :=
    { toFun := TangentLieCharTwo.val, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
  have hcomp : fst.comp (charTwoE₂LieHom K) = LieHom.id := by
    apply FreeLieAlgebra.hom_ext; intro i; fin_cases i <;> simp [fst, charTwoE₂LieHom]
  exact DFunLike.congr_fun hcomp x

private noncomputable def charTwoE₂LieEnd (K : Type*) [Field K] :
    Module.End K (FreeLieAlgebra K (Fin 2)) where
  toFun x := (charTwoE₂LieHom K x).der
  map_add' x y := by simp only [map_add]; rfl
  map_smul' r x := by simp only [map_smul]; rfl

private lemma charTwoE₂LieEnd_lie {K : Type*} [Field K] (x y : FreeLieAlgebra K (Fin 2)) :
    charTwoE₂LieEnd K ⁅x, y⁆ = ⁅x, charTwoE₂LieEnd K y⁆ + ⁅charTwoE₂LieEnd K x, y⁆ := by
  change (charTwoE₂LieHom K ⁅x, y⁆).der = _; rw [LieHom.map_lie]
  change ⁅(charTwoE₂LieHom K x).val, (charTwoE₂LieHom K y).der⁆ +
      ⁅(charTwoE₂LieHom K x).der, (charTwoE₂LieHom K y).val⁆ = _
  rw [charTwoE₂LieHom_val, charTwoE₂LieHom_val]; rfl

private noncomputable def charTwoD₂ (K : Type*) [Field K] :
    Derivation K (FreePoissonAlgebra K (Fin 2)) (FreePoissonAlgebra K (Fin 2)) :=
  SymmetricAlgebra.derivationOfEnd K (FreeLieAlgebra K (Fin 2)) (charTwoE₂LieEnd K)

private lemma charTwoD₂_of_zero {K : Type*} [Field K] :
    charTwoD₂ K (FreePoissonAlgebra.of K 0) = FreePoissonAlgebra.of K 0 := by
  rw [charTwoD₂, FreePoissonAlgebra.of_def, SymmetricAlgebra.derivationOfEnd_ι]
  change SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2))
    (charTwoE₂LieHom K (FreeLieAlgebra.of K 0)).der = _
  simp [charTwoE₂LieHom]

private lemma charTwoD₂_of_one {K : Type*} [Field K] :
    charTwoD₂ K (FreePoissonAlgebra.of K 1) = 0 := by
  rw [charTwoD₂, FreePoissonAlgebra.of_def, SymmetricAlgebra.derivationOfEnd_ι]
  change SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2))
    (charTwoE₂LieHom K (FreeLieAlgebra.of K 1)).der = 0
  simp [charTwoE₂LieHom]

private lemma charTwoD₂_isPoissonDerivation {K : Type*} [Field K] :
    (charTwoD₂ K).IsPoissonDerivation (FreePoissonAlgebra.bracket K (Fin 2)) := by
  refine isPoissonDerivation_of_eq_on_generators_charTwo
    (FreePoissonAlgebra.isPoissonBracket_bracket K (Fin 2)) (charTwoD₂ K)
    (SymmetricAlgebra.adjoin_range_ι K _) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [SymmetricAlgebra.liePoissonBracket_ι_ι, charTwoD₂,
    SymmetricAlgebra.derivationOfEnd_ι, SymmetricAlgebra.derivationOfEnd_ι,
    SymmetricAlgebra.derivationOfEnd_ι, charTwoE₂LieEnd_lie, map_add,
    SymmetricAlgebra.liePoissonBracket_ι_ι, SymmetricAlgebra.liePoissonBracket_ι_ι, add_comm]

private lemma charTwoD₁_comm_D₂ {K : Type*} [Field K] [CharP K 2]
    (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u) := by
  have hpois := (Derivation.isPoissonDerivation_iff _ _).mp (charTwoD₂_isPoissonDerivation (K := K))
  refine charTwo_gen_closed
    { carrier := {u | charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u)}
      zero_mem' := by
        change charTwoD₁ K (charTwoD₂ K 0) = charTwoD₂ K (charTwoD₁ K 0)
        rw [(charTwoD₂ K).map_zero, map_zero, (charTwoD₂ K).map_zero]
      add_mem' := fun {u v} hu hv ↦ by
        change charTwoD₁ K (charTwoD₂ K (u + v)) = charTwoD₂ K (charTwoD₁ K (u + v))
        change charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u) at hu
        change charTwoD₁ K (charTwoD₂ K v) = charTwoD₂ K (charTwoD₁ K v) at hv
        rw [(charTwoD₂ K).map_add, map_add, map_add, (charTwoD₂ K).map_add, hu, hv]
      smul_mem' := fun c {u} hu ↦ by
        change charTwoD₁ K (charTwoD₂ K (c • u)) = charTwoD₂ K (charTwoD₁ K (c • u))
        change charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u) at hu
        rw [(charTwoD₂ K).map_smul, map_smul, map_smul, (charTwoD₂ K).map_smul, hu] }
    (by
      change charTwoD₁ K (charTwoD₂ K 1) = charTwoD₂ K (charTwoD₁ K 1)
      rw [(charTwoD₂ K).map_one_eq_zero, map_zero,
        charTwoD₁_of_mem0 (SetLike.one_mem_graded _), (charTwoD₂ K).map_zero])
    (fun i ↦ by
      fin_cases i
      · change charTwoD₁ K (charTwoD₂ K (FreePoissonAlgebra.of K 0)) =
          charTwoD₂ K (charTwoD₁ K (FreePoissonAlgebra.of K 0))
        rw [charTwoD₂_of_zero,
          charTwoD₁_of_mem1 (FreePoissonAlgebra.of_mem_modSubmodule_one 0), charTwoD₂_of_zero]
      · change charTwoD₁ K (charTwoD₂ K (FreePoissonAlgebra.of K 1)) =
          charTwoD₂ K (charTwoD₁ K (FreePoissonAlgebra.of K 1))
        rw [charTwoD₂_of_one, map_zero,
          charTwoD₁_of_mem1 (FreePoissonAlgebra.of_mem_modSubmodule_one 1), charTwoD₂_of_one])
    (fun u hu v hv ↦ by
      change charTwoD₁ K (charTwoD₂ K (u * v)) = charTwoD₂ K (charTwoD₁ K (u * v))
      change charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u) at hu
      change charTwoD₁ K (charTwoD₂ K v) = charTwoD₂ K (charTwoD₁ K v) at hv
      rw [(charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, map_add, charTwoD₁_mul, charTwoD₁_mul,
        hu, hv, charTwoD₁_mul, (charTwoD₂ K).map_add, (charTwoD₂ K).leibniz,
        (charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring)
    (fun u hu v hv ↦ by
      change charTwoD₁ K (charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) u v)) =
        charTwoD₂ K (charTwoD₁ K (FreePoissonAlgebra.bracket K (Fin 2) u v))
      change charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K (charTwoD₁ K u) at hu
      change charTwoD₁ K (charTwoD₂ K v) = charTwoD₂ K (charTwoD₁ K v) at hv
      rw [hpois, map_add, charTwoD₁_bracket, charTwoD₁_bracket, hu, hv,
        charTwoD₁_bracket, (charTwoD₂ K).map_add, hpois, hpois]
      abel)
    u

private lemma charTwoD₂_idem {K : Type*} [Field K] [CharP K 2]
    (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u := by
  have hpois := (Derivation.isPoissonDerivation_iff _ _).mp (charTwoD₂_isPoissonDerivation (K := K))
  refine charTwo_gen_closed
    { carrier := {u | charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u}
      zero_mem' := by
        change charTwoD₂ K (charTwoD₂ K 0) = charTwoD₂ K 0
        rw [(charTwoD₂ K).map_zero, (charTwoD₂ K).map_zero]
      add_mem' := fun {u v} hu hv ↦ by
        change charTwoD₂ K (charTwoD₂ K (u + v)) = charTwoD₂ K (u + v)
        change charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u at hu
        change charTwoD₂ K (charTwoD₂ K v) = charTwoD₂ K v at hv
        rw [(charTwoD₂ K).map_add, (charTwoD₂ K).map_add, hu, hv]
      smul_mem' := fun c {u} hu ↦ by
        change charTwoD₂ K (charTwoD₂ K (c • u)) = charTwoD₂ K (c • u)
        change charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u at hu
        rw [(charTwoD₂ K).map_smul, (charTwoD₂ K).map_smul, hu] }
    (by
      change charTwoD₂ K (charTwoD₂ K 1) = charTwoD₂ K 1
      rw [(charTwoD₂ K).map_one_eq_zero, (charTwoD₂ K).map_zero])
    (fun i ↦ by
      fin_cases i
      · change charTwoD₂ K (charTwoD₂ K (FreePoissonAlgebra.of K 0)) =
          charTwoD₂ K (FreePoissonAlgebra.of K 0)
        rw [charTwoD₂_of_zero, charTwoD₂_of_zero]
      · change charTwoD₂ K (charTwoD₂ K (FreePoissonAlgebra.of K 1)) =
          charTwoD₂ K (FreePoissonAlgebra.of K 1)
        rw [charTwoD₂_of_one, (charTwoD₂ K).map_zero])
    (fun u hu v hv ↦ by
      change charTwoD₂ K (charTwoD₂ K (u * v)) = charTwoD₂ K (u * v)
      change charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u at hu
      change charTwoD₂ K (charTwoD₂ K v) = charTwoD₂ K v at hv
      rw [(charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, (charTwoD₂ K).map_add,
        (charTwoD₂ K).leibniz, (charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hu, hv]
      calc (u * charTwoD₂ K v + charTwoD₂ K v * charTwoD₂ K u) +
            (v * charTwoD₂ K u + charTwoD₂ K u * charTwoD₂ K v)
          = (u * charTwoD₂ K v + v * charTwoD₂ K u) +
              (charTwoD₂ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₂ K v) := by ring
        _ = u * charTwoD₂ K v + v * charTwoD₂ K u := by rw [charTwo_add_self, add_zero])
    (fun u hu v hv ↦ by
      change charTwoD₂ K (charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) u v)) =
        charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) u v)
      change charTwoD₂ K (charTwoD₂ K u) = charTwoD₂ K u at hu
      change charTwoD₂ K (charTwoD₂ K v) = charTwoD₂ K v at hv
      rw [hpois, (charTwoD₂ K).map_add, hpois, hpois, hu, hv]
      calc (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) v +
              FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) (charTwoD₂ K v)) +
            (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) (charTwoD₂ K v) +
              FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₂ K v))
          = (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) v +
              FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₂ K v)) +
            (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) (charTwoD₂ K v) +
              FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) (charTwoD₂ K v)) := by abel
        _ = FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K u) v +
              FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₂ K v) := by
            rw [charTwo_add_self, add_zero])
    u

private noncomputable def charTwoBracket (K : Type*) [Field K] :
    FreePoissonAlgebra K (Fin 2) →ₗ[K]
      FreePoissonAlgebra K (Fin 2) →ₗ[K] FreePoissonAlgebra K (Fin 2) where
  toFun u :=
    { toFun := fun v ↦
        FreePoissonAlgebra.bracket K (Fin 2) u v +
          charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v
      map_add' := fun v₁ v₂ ↦ by simp only [map_add]; ring
      map_smul' := fun c v ↦ by
        simp only [map_smul, (charTwoD₂ K).map_smul, RingHom.id_apply, mul_smul_comm, smul_add] }
  map_add' u₁ u₂ := by
    ext v; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' c u := by
    ext v
    simp only [map_smul, (charTwoD₂ K).map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, RingHom.id_apply, smul_mul_assoc, smul_add]

private lemma charTwoBracket_isPoissonBracket (K : Type*) [Field K] [CharP K 2] :
    (charTwoBracket K).IsPoissonBracket := by
  have hbr := FreePoissonAlgebra.isPoissonBracket_bracket K (Fin 2)
  have hpois := (Derivation.isPoissonDerivation_iff _ _).mp (charTwoD₂_isPoissonDerivation (K := K))
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun u ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · change FreePoissonAlgebra.bracket K (Fin 2) u u +
        charTwoD₁ K u * charTwoD₂ K u + charTwoD₂ K u * charTwoD₁ K u = 0
    rw [hbr.apply_self, zero_add, mul_comm (charTwoD₂ K u), charTwo_add_self]
  · change
      (FreePoissonAlgebra.bracket K (Fin 2) u
        (FreePoissonAlgebra.bracket K (Fin 2) v w +
          charTwoD₁ K v * charTwoD₂ K w + charTwoD₂ K v * charTwoD₁ K w) +
        charTwoD₁ K u * charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) v w +
          charTwoD₁ K v * charTwoD₂ K w + charTwoD₂ K v * charTwoD₁ K w) +
        charTwoD₂ K u * charTwoD₁ K (FreePoissonAlgebra.bracket K (Fin 2) v w +
          charTwoD₁ K v * charTwoD₂ K w + charTwoD₂ K v * charTwoD₁ K w)) +
      (FreePoissonAlgebra.bracket K (Fin 2) v
        (FreePoissonAlgebra.bracket K (Fin 2) w u +
          charTwoD₁ K w * charTwoD₂ K u + charTwoD₂ K w * charTwoD₁ K u) +
        charTwoD₁ K v * charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) w u +
          charTwoD₁ K w * charTwoD₂ K u + charTwoD₂ K w * charTwoD₁ K u) +
        charTwoD₂ K v * charTwoD₁ K (FreePoissonAlgebra.bracket K (Fin 2) w u +
          charTwoD₁ K w * charTwoD₂ K u + charTwoD₂ K w * charTwoD₁ K u)) +
      (FreePoissonAlgebra.bracket K (Fin 2) w
        (FreePoissonAlgebra.bracket K (Fin 2) u v +
          charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v) +
        charTwoD₁ K w * charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) u v +
          charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v) +
        charTwoD₂ K w * charTwoD₁ K (FreePoissonAlgebra.bracket K (Fin 2) u v +
          charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v)) = 0
    simp only [map_add, (charTwoD₂ K).map_add, hbr.leibniz_right, hpois, charTwoD₁_bracket,
      (charTwoD₂ K).leibniz, smul_eq_mul, charTwoD₁_mul, charTwoD₁_comm_D₂,
      charTwoD₁_idem, charTwoD₂_idem]
    have hjac := hbr.jacobi u v w
    have h_eq := charTwo_add_self (K := K)
    have hself : ∀ x, FreePoissonAlgebra.bracket K (Fin 2) x x = 0 :=
      ((LinearMap.isPoissonBracket_iff _).mp hbr).1
    have hanti : ∀ a b, FreePoissonAlgebra.bracket K (Fin 2) a b +
        FreePoissonAlgebra.bracket K (Fin 2) b a = 0 := by
      intro a b
      have h := hself (a + b)
      simp only [map_add, LinearMap.add_apply, hself a, hself b, zero_add, add_zero] at h
      rw [add_comm] at h
      exact h
    linear_combination hjac +
      (charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v) • h_eq (charTwoD₂ K w) +
      (charTwoD₁ K v * charTwoD₂ K w + charTwoD₂ K v * charTwoD₁ K w) • h_eq (charTwoD₂ K u) +
      (charTwoD₁ K w * charTwoD₂ K u + charTwoD₂ K w * charTwoD₁ K u) • h_eq (charTwoD₂ K v) +
      (charTwoD₂ K (charTwoD₁ K u) * charTwoD₂ K v) • h_eq (charTwoD₁ K w) +
      (charTwoD₂ K (charTwoD₁ K v) * charTwoD₂ K w) • h_eq (charTwoD₁ K u) +
      (charTwoD₂ K (charTwoD₁ K w) * charTwoD₂ K u) • h_eq (charTwoD₁ K v) +
      charTwoD₂ K w • (hanti (charTwoD₁ K u) v +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) u (charTwoD₁ K v))) +
      charTwoD₂ K u • (hanti (charTwoD₁ K v) w +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) v (charTwoD₁ K w))) +
      charTwoD₂ K v • (hanti (charTwoD₁ K w) u +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) w (charTwoD₁ K u))) +
      charTwoD₁ K v • (hanti u (charTwoD₂ K w) +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) w (charTwoD₂ K u))) +
      charTwoD₁ K w • (hanti u (charTwoD₂ K v) +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) v (charTwoD₂ K u))) +
      charTwoD₁ K u • (hanti v (charTwoD₂ K w) +
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) w (charTwoD₂ K v))) +
      (charTwoD₂ K w * charTwoD₁ K v) • h_eq (charTwoD₁ K u) -
      (charTwoD₂ K w * charTwoD₁ K v) • h_eq (charTwoD₂ K u) +
      (charTwoD₂ K w * charTwoD₁ K v) • h_eq (charTwoD₂ K (charTwoD₁ K u)) -
      (charTwoD₂ K w * charTwoD₂ K v) • h_eq (charTwoD₁ K u) +
      (charTwoD₁ K v * charTwoD₁ K w) • h_eq (charTwoD₂ K u) +
      (charTwoD₁ K w * charTwoD₂ K v) • h_eq (charTwoD₁ K u) -
      (charTwoD₁ K w * charTwoD₂ K v) • h_eq (charTwoD₂ K u) +
      (charTwoD₁ K w * charTwoD₂ K (charTwoD₁ K v)) • h_eq (charTwoD₂ K u) +
      (charTwoD₂ K v * charTwoD₁ K u) • h_eq (charTwoD₂ K (charTwoD₁ K w)) +
      charTwoD₁ K w • (hanti u (charTwoD₂ K v) -
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K v) u)) +
      charTwoD₁ K w • (hanti (charTwoD₂ K u) v -
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) v (charTwoD₂ K u))) +
      charTwoD₁ K u • (hanti (charTwoD₂ K v) w -
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) w (charTwoD₂ K v))) +
      charTwoD₁ K u • (hanti v (charTwoD₂ K w) -
        h_eq (FreePoissonAlgebra.bracket K (Fin 2) (charTwoD₂ K w) v))
  · change FreePoissonAlgebra.bracket K (Fin 2) u (v * w) +
        charTwoD₁ K u * charTwoD₂ K (v * w) + charTwoD₂ K u * charTwoD₁ K (v * w) =
      (FreePoissonAlgebra.bracket K (Fin 2) u v +
        charTwoD₁ K u * charTwoD₂ K v + charTwoD₂ K u * charTwoD₁ K v) * w +
        v * (FreePoissonAlgebra.bracket K (Fin 2) u w +
          charTwoD₁ K u * charTwoD₂ K w + charTwoD₂ K u * charTwoD₁ K w)
    rw [hbr.leibniz_right, (charTwoD₂ K).leibniz, charTwoD₁_mul]
    ring

private noncomputable def charTwoTwistEnd (K : Type*) [Field K] [CharP K 2] :
    FreePoissonAlgebra K (Fin 2) →ₐ[K] FreePoissonAlgebra K (Fin 2) :=
  FreePoissonAlgebra.lift (charTwoBracket_isPoissonBracket K) (FreePoissonAlgebra.of K)

private lemma charTwoTwistEnd_of {K : Type*} [Field K] [CharP K 2] (i : Fin 2) :
    charTwoTwistEnd K (FreePoissonAlgebra.of K i) = FreePoissonAlgebra.of K i :=
  FreePoissonAlgebra.lift_of (charTwoBracket_isPoissonBracket K) (FreePoissonAlgebra.of K) i

private lemma charTwoTwistEnd_bracket {K : Type*} [Field K] [CharP K 2]
    (u v : FreePoissonAlgebra K (Fin 2)) :
    charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2) u v) =
      charTwoBracket K (charTwoTwistEnd K u) (charTwoTwistEnd K v) :=
  (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (FreePoissonAlgebra.isPoissonAlgHom_lift
      (charTwoBracket_isPoissonBracket K) (FreePoissonAlgebra.of K)) u v

private lemma charTwoD₂_mem_modSubmodule {K : Type*} [Field K] [CharP K 2]
    {r : ZMod 2} {u : FreePoissonAlgebra K (Fin 2)}
    (hu : u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r) :
    charTwoD₂ K u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r := by
  fin_cases r
  · have h0 : charTwoD₁ K (charTwoD₂ K u) = 0 := by
      rw [charTwoD₁_comm_D₂, charTwoD₁_of_mem0 hu, map_zero]
    have hd := charTwo_decomp2 (charTwoD₂ K u)
    rw [h0, add_zero] at hd
    rw [hd]
    exact (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K (Fin 2) 2)
      (charTwoD₂ K u) 0).2
  · have h1 : charTwoD₁ K (charTwoD₂ K u) = charTwoD₂ K u := by
      rw [charTwoD₁_comm_D₂, charTwoD₁_of_mem1 hu]
    rw [← h1]
    exact charTwoD₁_mem _

private lemma charTwoD₁_mul_D₂_mem_modSubmodule {K : Type*} [Field K] [CharP K 2]
    {r₁ r₂ : ZMod 2} {a b : FreePoissonAlgebra K (Fin 2)}
    (ha : a ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r₁)
    (hb : b ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r₂) :
    charTwoD₁ K a * charTwoD₂ K b ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 (r₁ + r₂) := by
  fin_cases r₁
  · rw [charTwoD₁_of_mem0 ha, zero_mul]; exact zero_mem _
  · rw [charTwoD₁_of_mem1 ha]
    exact SetLike.mul_mem_graded ha (charTwoD₂_mem_modSubmodule hb)

private lemma charTwoTwistEnd_mem_modSubmodule {K : Type*} [Field K] [CharP K 2]
    (r : ZMod 2) (u : FreePoissonAlgebra K (Fin 2))
    (hu : u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r) :
    charTwoTwistEnd K u ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 r := by
  have hword : ∀ w : FreeMagma (Fin 2),
      charTwoTwistEnd K
          (SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2)) (TauCeti.FreeLieAlgebra.word K w)) ∈
        FreePoissonAlgebra.modSubmodule K (Fin 2) 2 (w.length : ZMod 2) := by
    intro w
    induction w with
    | ih1 i =>
      rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def, FreeMagma.length,
        Nat.cast_one, charTwoTwistEnd_of]
      exact FreePoissonAlgebra.of_mem_modSubmodule_one i
    | ih2 a b iha ihb =>
      rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
      change charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2) _ _) ∈ _
      rw [charTwoTwistEnd_bracket]
      have hlen : ((a * b).length : ZMod 2) = (a.length : ZMod 2) + (b.length : ZMod 2) := by
        simp only [FreeMagma.length, Nat.cast_add]
      rw [hlen]
      change FreePoissonAlgebra.bracket K (Fin 2) _ _ +
          charTwoD₁ K _ * charTwoD₂ K _ + charTwoD₂ K _ * charTwoD₁ K _ ∈ _
      refine Submodule.add_mem _ (Submodule.add_mem _
        (FreePoissonAlgebra.bracket_mem_modSubmodule iha ihb)
        (charTwoD₁_mul_D₂_mem_modSubmodule iha ihb)) ?_
      rw [mul_comm, add_comm (a.length : ZMod 2)]
      exact charTwoD₁_mul_D₂_mem_modSubmodule ihb iha
  refine TauCeti.coarsenGrading_induction hu
    (fun n hn x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _) fun x y hx hy ↦ by
      rw [map_add]; exact Submodule.add_mem _ hx hy
  have hn' : (n : ZMod 2) = r := by simpa only [Nat.coe_castAddMonoidHom] using hn
  rw [FreePoissonAlgebra.homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    have hprod : ∀ l : List (FreeMagma (Fin 2)),
        charTwoTwistEnd K (l.map fun w ↦ SymmetricAlgebra.ι K (FreeLieAlgebra K (Fin 2))
            (TauCeti.FreeLieAlgebra.word K w)).prod ∈
          FreePoissonAlgebra.modSubmodule K (Fin 2) 2
            ((l.map FreeMagma.length).sum : ZMod 2) := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, map_one, List.sum_nil, Nat.cast_zero]
        exact SetLike.algebraMap_mem_graded (FreePoissonAlgebra.modSubmodule K (Fin 2) 2) (1 : K)
      | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, Nat.cast_add]
        exact FreePoissonAlgebra.mul_mem_modSubmodule (hword w) ih
    rw [← hn', ← hl]
    exact hprod l
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma charTwoD₁_twistEnd {K : Type*} [Field K] [CharP K 2]
    (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₁ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₁ K u) := by
  let M := FreePoissonAlgebra.modSubmodule K (Fin 2) 2
  let u₀ : FreePoissonAlgebra K (Fin 2) := DirectSum.decompose M u 0
  have hu₀ : u₀ ∈ M 0 := (DirectSum.decompose M u 0).2
  conv_lhs => rw [charTwo_decomp2 u]
  rw [map_add, map_add, charTwoD₁_of_mem0 (charTwoTwistEnd_mem_modSubmodule 0 u₀ hu₀), zero_add,
    charTwoD₁_of_mem1 (charTwoTwistEnd_mem_modSubmodule 1 (charTwoD₁ K u) (charTwoD₁_mem u))]

private lemma charTwoD₂_twistEnd {K : Type*} [Field K] [CharP K 2]
    (u : FreePoissonAlgebra K (Fin 2)) :
    charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u) := by
  have hpois := (Derivation.isPoissonDerivation_iff _ _).mp (charTwoD₂_isPoissonDerivation (K := K))
  refine charTwo_gen_closed
    { carrier := {u | charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u)}
      zero_mem' := by
        change charTwoD₂ K (charTwoTwistEnd K 0) = charTwoTwistEnd K (charTwoD₂ K 0)
        rw [map_zero, (charTwoD₂ K).map_zero, map_zero]
      add_mem' := fun {u v} hu hv ↦ by
        change charTwoD₂ K (charTwoTwistEnd K (u + v)) = charTwoTwistEnd K (charTwoD₂ K (u + v))
        change charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u) at hu
        change charTwoD₂ K (charTwoTwistEnd K v) = charTwoTwistEnd K (charTwoD₂ K v) at hv
        rw [map_add, (charTwoD₂ K).map_add, (charTwoD₂ K).map_add, map_add, hu, hv]
      smul_mem' := fun c {u} hu ↦ by
        change charTwoD₂ K (charTwoTwistEnd K (c • u)) = charTwoTwistEnd K (charTwoD₂ K (c • u))
        change charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u) at hu
        rw [map_smul, (charTwoD₂ K).map_smul, (charTwoD₂ K).map_smul, map_smul, hu] }
    (by
      change charTwoD₂ K (charTwoTwistEnd K 1) = charTwoTwistEnd K (charTwoD₂ K 1)
      rw [map_one, (charTwoD₂ K).map_one_eq_zero, map_zero])
    (fun i ↦ by
      fin_cases i
      · change charTwoD₂ K (charTwoTwistEnd K (FreePoissonAlgebra.of K 0)) =
          charTwoTwistEnd K (charTwoD₂ K (FreePoissonAlgebra.of K 0))
        rw [charTwoTwistEnd_of, charTwoD₂_of_zero, charTwoTwistEnd_of]
      · change charTwoD₂ K (charTwoTwistEnd K (FreePoissonAlgebra.of K 1)) =
          charTwoTwistEnd K (charTwoD₂ K (FreePoissonAlgebra.of K 1))
        rw [charTwoTwistEnd_of, charTwoD₂_of_one, map_zero])
    (fun u hu v hv ↦ by
      change charTwoD₂ K (charTwoTwistEnd K (u * v)) = charTwoTwistEnd K (charTwoD₂ K (u * v))
      change charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u) at hu
      change charTwoD₂ K (charTwoTwistEnd K v) = charTwoTwistEnd K (charTwoD₂ K v) at hv
      rw [map_mul, (charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, hu, hv,
        (charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])
    (fun u hu v hv ↦ by
      change charTwoD₂ K (charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2) u v)) =
        charTwoTwistEnd K (charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2) u v))
      change charTwoD₂ K (charTwoTwistEnd K u) = charTwoTwistEnd K (charTwoD₂ K u) at hu
      change charTwoD₂ K (charTwoTwistEnd K v) = charTwoTwistEnd K (charTwoD₂ K v) at hv
      rw [charTwoTwistEnd_bracket, hpois]
      change charTwoD₂ K (FreePoissonAlgebra.bracket K (Fin 2)
            (charTwoTwistEnd K u) (charTwoTwistEnd K v) +
          charTwoD₁ K (charTwoTwistEnd K u) * charTwoD₂ K (charTwoTwistEnd K v) +
          charTwoD₂ K (charTwoTwistEnd K u) * charTwoD₁ K (charTwoTwistEnd K v)) = _
      rw [(charTwoD₂ K).map_add, (charTwoD₂ K).map_add, hpois, (charTwoD₂ K).leibniz,
        (charTwoD₂ K).leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← charTwoD₁_comm_D₂, ← charTwoD₁_comm_D₂, charTwoD₂_idem, charTwoD₂_idem, hu, hv,
        map_add, charTwoTwistEnd_bracket, charTwoTwistEnd_bracket]
      dsimp only [charTwoBracket, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hu, ← hv, charTwoD₁_comm_D₂, charTwoD₁_comm_D₂,
        charTwoD₂_idem, charTwoD₂_idem, hu, hv]
      ring)
    u

private lemma charTwoTwistEnd_comp_self (K : Type*) [Field K] [CharP K 2] :
    (charTwoTwistEnd K).comp (charTwoTwistEnd K) =
      AlgHom.id K (FreePoissonAlgebra K (Fin 2)) := by
  refine FreePoissonAlgebra.poissonAlgHom_ext
    (FreePoissonAlgebra.isPoissonBracket_bracket K (Fin 2)) ?_
    (LinearMap.isPoissonAlgHom_id _) (fun i ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, charTwoTwistEnd_of, AlgHom.coe_id, id_eq])
  rw [LinearMap.isPoissonAlgHom_iff]
  intro u v
  simp only [AlgHom.coe_comp, Function.comp_apply]
  conv_lhs => rw [charTwoTwistEnd_bracket]
  change charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2)
        (charTwoTwistEnd K u) (charTwoTwistEnd K v) +
      charTwoD₁ K (charTwoTwistEnd K u) * charTwoD₂ K (charTwoTwistEnd K v) +
      charTwoD₂ K (charTwoTwistEnd K u) * charTwoD₁ K (charTwoTwistEnd K v)) =
    FreePoissonAlgebra.bracket K (Fin 2)
      (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v))
  rw [map_add, map_add, charTwoTwistEnd_bracket, map_mul, map_mul,
    ← charTwoD₁_twistEnd, ← charTwoD₂_twistEnd, ← charTwoD₁_twistEnd, ← charTwoD₂_twistEnd]
  change (FreePoissonAlgebra.bracket K (Fin 2)
        (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v)) +
      charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
        charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
      charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
        charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v))) +
    charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
      charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
    charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
      charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v)) =
    FreePoissonAlgebra.bracket K (Fin 2)
      (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v))
  calc (FreePoissonAlgebra.bracket K (Fin 2)
          (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v)) +
        charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
          charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
        charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
          charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v))) +
      charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
        charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
      charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
        charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v))
      = FreePoissonAlgebra.bracket K (Fin 2)
          (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v)) +
        ((charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
            charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
          charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
            charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K v))) +
         (charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
            charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v)) +
          charTwoD₂ K (charTwoTwistEnd K (charTwoTwistEnd K u)) *
            charTwoD₁ K (charTwoTwistEnd K (charTwoTwistEnd K v)))) := by ring
    _ = FreePoissonAlgebra.bracket K (Fin 2)
          (charTwoTwistEnd K (charTwoTwistEnd K u)) (charTwoTwistEnd K (charTwoTwistEnd K v)) := by
        rw [charTwo_add_self, charTwo_add_self, add_zero, add_zero]

private noncomputable def charTwoVeroneseAut (K : Type*) [Field K] [CharP K 2] :
    poissonVeroneseAutSubgroup K (Fin 2) 2 :=
  let β_eq : FreePoissonAlgebra K (Fin 2) ≃ₐ[K] FreePoissonAlgebra K (Fin 2) :=
    AlgEquiv.ofAlgHom (charTwoTwistEnd K) (charTwoTwistEnd K)
      (charTwoTwistEnd_comp_self K) (charTwoTwistEnd_comp_self K)
  have hβ_ver : ∀ a ∈ GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2,
      β_eq a ∈ GradedAlgebra.veroneseSubalgebra
        (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2 := by
    intro a ha
    rw [FreePoissonAlgebra.mem_veroneseSubalgebra_iff_mem_modSubmodule_zero] at ha ⊢
    exact charTwoTwistEnd_mem_modSubmodule 0 a ha
  have hβ_ver_symm : ∀ a ∈ GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2,
      β_eq.symm a ∈ GradedAlgebra.veroneseSubalgebra
        (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2 := hβ_ver
  let α_alg := algEquivRestrictSubalgebra β_eq
    (GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2)
    hβ_ver hβ_ver_symm
  ⟨α_alg, by
    change IsVeronesePoissonAlgEquiv K (Fin 2) 2 α_alg
    rw [isVeronesePoissonAlgEquiv_iff]
    intro a b
    apply Subtype.ext
    dsimp only [α_alg]
    simp only [FreePoissonAlgebra.coe_veroneseBracket_apply]
    rw [coe_algEquivRestrictSubalgebra_apply, coe_algEquivRestrictSubalgebra_apply,
      coe_algEquivRestrictSubalgebra_apply]
    dsimp only [β_eq]
    rw [AlgEquiv.ofAlgHom_apply, AlgEquiv.ofAlgHom_apply, AlgEquiv.ofAlgHom_apply]
    simp only [FreePoissonAlgebra.coe_veroneseBracket_apply]
    change charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2) a.1 b.1) =
      FreePoissonAlgebra.bracket K (Fin 2) (charTwoTwistEnd K a.1) (charTwoTwistEnd K b.1)
    rw [charTwoTwistEnd_bracket]
    have ha0 : a.1 ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 0 :=
      FreePoissonAlgebra.mem_veroneseSubalgebra_iff_mem_modSubmodule_zero.mp a.2
    have hb0 : b.1 ∈ FreePoissonAlgebra.modSubmodule K (Fin 2) 2 0 :=
      FreePoissonAlgebra.mem_veroneseSubalgebra_iff_mem_modSubmodule_zero.mp b.2
    change FreePoissonAlgebra.bracket K (Fin 2) (charTwoTwistEnd K a.1) (charTwoTwistEnd K b.1) +
        charTwoD₁ K (charTwoTwistEnd K a.1) * charTwoD₂ K (charTwoTwistEnd K b.1) +
        charTwoD₂ K (charTwoTwistEnd K a.1) * charTwoD₁ K (charTwoTwistEnd K b.1) =
      FreePoissonAlgebra.bracket K (Fin 2) (charTwoTwistEnd K a.1) (charTwoTwistEnd K b.1)
    rw [charTwoD₁_of_mem0 (charTwoTwistEnd_mem_modSubmodule 0 a.1 ha0),
      charTwoD₁_of_mem0 (charTwoTwistEnd_mem_modSubmodule 0 b.1 hb0)]
    ring⟩

private lemma not_veronese_poissonAlgEquiv_extension_of_charTwo
    (K : Type*) [Field K] [CharP K 2]
    (β : modGradedPoissonAlgEquivSubgroup K (Fin 2) 2) :
    poissonVeroneseRestrictHom K (Fin 2) 2 β ≠ charTwoVeroneseAut K := by
  intro hβ_eq
  let P := FreePoissonAlgebra K (Fin 2)
  let x₀ : P := FreePoissonAlgebra.of K 0
  let x₁ : P := FreePoissonAlgebra.of K 1
  have hx₀_sq_mem : x₀ ^ 2 ∈ GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2 :=
    GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl <| by
      simpa only [smul_eq_mul] using
        SetLike.pow_mem_graded 2 (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (0 : Fin 2))
  have hx₁_sq_mem : x₁ ^ 2 ∈ GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2 :=
    GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl <| by
      simpa only [smul_eq_mul] using
        SetLike.pow_mem_graded 2 (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (1 : Fin 2))
  have hbr_mem : FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁ ∈
      GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K (Fin 2)) 2 :=
    GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl <| by
      simpa only [Nat.reduceAdd] using FreePoissonAlgebra.bracket_mem_homogeneousSubmodule
        (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (0 : Fin 2))
        (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (1 : Fin 2))
  have hβ_x₀_sq : β.1 (x₀ ^ 2) = x₀ ^ 2 := by
    have h1 := congrArg (fun g : poissonVeroneseAutSubgroup K (Fin 2) 2 ↦
      (g.1 ⟨x₀ ^ 2, hx₀_sq_mem⟩).1) hβ_eq
    rw [coe_poissonVeroneseRestrictHom_apply] at h1
    rw [h1]
    change charTwoTwistEnd K (x₀ ^ 2) = x₀ ^ 2
    rw [map_pow, charTwoTwistEnd_of]
  have hβ_x₁_sq : β.1 (x₁ ^ 2) = x₁ ^ 2 := by
    have h1 := congrArg (fun g : poissonVeroneseAutSubgroup K (Fin 2) 2 ↦
      (g.1 ⟨x₁ ^ 2, hx₁_sq_mem⟩).1) hβ_eq
    rw [coe_poissonVeroneseRestrictHom_apply] at h1
    rw [h1]
    change charTwoTwistEnd K (x₁ ^ 2) = x₁ ^ 2
    rw [map_pow, charTwoTwistEnd_of]
  have hβ_x₀ : β.1 x₀ = x₀ := by
    have hsq0 : (β.1 x₀ - x₀) ^ 2 = 0 := by
      calc (β.1 x₀ - x₀) ^ 2 = (β.1 x₀ + x₀) ^ 2 := by rw [charTwo_sub_eq_add]
        _ = (β.1 x₀) ^ 2 + x₀ ^ 2 + (β.1 x₀ * x₀ + β.1 x₀ * x₀) := by ring
        _ = (β.1 x₀) ^ 2 + x₀ ^ 2 := by rw [charTwo_add_self, add_zero]
        _ = β.1 (x₀ ^ 2) + x₀ ^ 2 := by rw [map_pow]
        _ = x₀ ^ 2 + x₀ ^ 2 := by rw [hβ_x₀_sq]
        _ = 0 := charTwo_add_self _
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega : 2 ≠ 0)).mp hsq0)
  have hβ_x₁ : β.1 x₁ = x₁ := by
    have hsq0 : (β.1 x₁ - x₁) ^ 2 = 0 := by
      calc (β.1 x₁ - x₁) ^ 2 = (β.1 x₁ + x₁) ^ 2 := by rw [charTwo_sub_eq_add]
        _ = (β.1 x₁) ^ 2 + x₁ ^ 2 + (β.1 x₁ * x₁ + β.1 x₁ * x₁) := by ring
        _ = (β.1 x₁) ^ 2 + x₁ ^ 2 := by rw [charTwo_add_self, add_zero]
        _ = β.1 (x₁ ^ 2) + x₁ ^ 2 := by rw [map_pow]
        _ = x₁ ^ 2 + x₁ ^ 2 := by rw [hβ_x₁_sq]
        _ = 0 := charTwo_add_self _
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega : 2 ≠ 0)).mp hsq0)
  have hβ_br_fixed : β.1 (FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁) =
      FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁ := by
    rw [(isPoissonAlgEquiv_iff K (Fin 2) β.1).mp β.2.1, hβ_x₀, hβ_x₁]
  have hβ_br_shifted : β.1 (FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁) =
      FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁ + x₀ * x₁ := by
    have h1 := congrArg (fun g : poissonVeroneseAutSubgroup K (Fin 2) 2 ↦
      (g.1 ⟨FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁, hbr_mem⟩).1) hβ_eq
    rw [coe_poissonVeroneseRestrictHom_apply] at h1
    rw [h1]
    change charTwoTwistEnd K (FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁) = _
    rw [charTwoTwistEnd_bracket, charTwoTwistEnd_of, charTwoTwistEnd_of]
    change FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁ +
        charTwoD₁ K x₀ * charTwoD₂ K x₁ + charTwoD₂ K x₀ * charTwoD₁ K x₁ = _
    rw [charTwoD₁_of_mem1 (FreePoissonAlgebra.of_mem_modSubmodule_one 0),
      charTwoD₁_of_mem1 (FreePoissonAlgebra.of_mem_modSubmodule_one 1),
      charTwoD₂_of_zero, charTwoD₂_of_one, mul_zero, add_zero]
  have hprod0 : x₀ * x₁ = 0 :=
    add_left_cancel (a := FreePoissonAlgebra.bracket K (Fin 2) x₀ x₁)
      (by rw [add_zero, ← hβ_br_shifted, hβ_br_fixed])
  rcases mul_eq_zero.mp hprod0 with hx₀0 | hx₁0
  · exact MvPolynomial.X_ne_zero (R := K)
      (σ := Fin 2 ⊕ FreeLieAlgebra.HomogeneousBasisIndex K (Fin 2)) (Sum.inl (0 : Fin 2))
      (by simpa [x₀, FreePoissonAlgebra.equivMvPolynomial_of] using
        congrArg (FreePoissonAlgebra.equivMvPolynomial K (Fin 2)) hx₀0)
  · exact MvPolynomial.X_ne_zero (R := K)
      (σ := Fin 2 ⊕ FreeLieAlgebra.HomogeneousBasisIndex K (Fin 2)) (Sum.inl (1 : Fin 2))
      (by simpa [x₁, FreePoissonAlgebra.equivMvPolynomial_of] using
        congrArg (FreePoissonAlgebra.equivMvPolynomial K (Fin 2)) hx₁0)

/-- Counterexample showing that `(d : K) ≠ 0` (`char K ∤ d`) cannot be omitted from Theorem 1 or
Corollary 1: over `K = AlgebraicClosure (ZMod 2)` (which is
algebraically closed, hence closed under all `d`-th roots) with `σ = Fin 2` (`n = 2`) and `d = 2`,
there exists a Poisson `K`-algebra automorphism `α` of the `2`-nd Veronese subalgebra `P_0`
sending `{x_0, x_1} ↦ {x_0, x_1} + x_0 * x_1` that is not induced by any `2`-graded Poisson
`K`-algebra automorphism of `FreePoissonAlgebra K (Fin 2)`. -/
theorem exists_not_veronese_poissonAlgEquiv_extension_char_two :
    let K := AlgebraicClosure (ZMod 2)
    (∀ c : K, ∃ r : K, r ^ 2 = c) ∧
    ∃ α : poissonVeroneseAutSubgroup K (Fin 2) 2,
      ∀ β : modGradedPoissonAlgEquivSubgroup K (Fin 2) 2,
        poissonVeroneseRestrictHom K (Fin 2) 2 β ≠ α := by
  dsimp only
  let K := AlgebraicClosure (ZMod 2)
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  exact ⟨fun c ↦ IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < 2),
    charTwoVeroneseAut K, not_veronese_poissonAlgEquiv_extension_of_charTwo K⟩

end Papers.arxiv_2307_07823
