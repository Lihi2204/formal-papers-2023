module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v1, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.PowerSystemsMatrices

/-!
# Row-Wise Matrix-Vector Evaluation for Concrete Section 3 Matrices

Exact row-wise evaluation `powerA'_mulVec_add_poweraDG_mulVec` of the concrete power-system
constraint matrices `powerA'` and `poweraDG`.

## Main results

- `powerA'_mulVec_add_poweraDG_mulVec`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section MulVecEvaluation
open Sum (inl inr)
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}

private lemma sum_ite_eq_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℝ)
    (v : α → ℝ) : (∑ x : α, (if x = a then c else 0) * v x) = c * v a := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_and_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (c : ℝ) (v : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if x = a ∧ y = b then c else 0) * v x y) = c * v a b := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_t_mul {α : Type*} [Fintype α] (t : Fin nT) (f : α → ℝ) (v : α → Fin nT → ℝ) :
    (∑ a : α, ∑ t' : Fin nT, (if t' = t then f a else 0) * v a t') = ∑ a : α, f a * v a t :=
  Finset.sum_congr rfl fun _ _ ↦ sum_ite_eq_mul t _ _

private lemma sum_ite_fst_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (g : β → ℝ) (v : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if x = a then g y else 0) * v x y) = ∑ y : β, g y * v a y := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ sum_ite_eq_mul a _ _

private lemma sum_ite_scale {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (c : ℝ) (f : α → ℝ) :
    (∑ a : α, (if P a then c else 0) * f a) = c * ∑ a : α, if P a then f a else 0 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

section MulVecHelpers
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable (rootBus : B) (genBus : N_G → B) (storageBus : N_S → B)
variable (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
variable (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)

private lemma powerA'_mulVec_eq11e (y' : PowerY' N_G N_DG N_S L B nT →
    ℝ) (pos : Bool) (t : Fin nT) :
    (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax *ᵥ y')
        (.eq11e pos t) = (if pos then (1 : ℝ) else -1) *
        (y' (inl (.deltaPsl t)) + (∑ g : N_G, (y' (inl (.pgPlus g t)) + y' (inl (.pgMinus g t)))) +
          (∑ i : N_DG, (y' (inl (.pdgPlus i t)) + y' (inl (.pdgMinus i t)))) +
          ∑ s : N_S, (y' (inl (.pdch s t)) - y' (inl (.pch s t)))) := by
  rw [mulVec, dotProduct, sum_powerY']; cases pos
  · simp only [powerA'_eq11e, Bool.false_eq_true, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
      neg_neg, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · simp only [powerA'_eq11e, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, one_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

private lemma powerA'_mulVec_eq13ab (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (pos : Bool) (k : B)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.eq13ab pos k t) = (if pos then (1 : ℝ) else -1) *
        ((∑ g : N_G, if genBus g = k then y' (inl (.pgReg g t)) else 0) +
          (∑ s : N_S, if storageBus s = k then y' (inl (.pdch s t)) - y' (inl (.pch s t)) else 0) +
          (if k = rootBus then y' (inl (.deltaPsl t)) else 0) -
          nodalNetOutflow src dst (fun e t' ↦ y' (inl (.pBranch e t'))) k t) := by
  rw [mulVec, dotProduct, sum_powerY', nodalNetOutflow_apply]
  simp only [powerA'_eq13ab, zero_mul, Finset.sum_const_zero, add_zero]
  rw [sum_ite_t_mul, sum_ite_eq_mul, sum_ite_t_mul, sum_ite_t_mul, sum_ite_t_mul]
  let sgn : ℝ := if pos then 1 else -1
  have hBr : (∑ e : L, sgn * (-(if src e = k then 1 else 0) + (if dst e = k then 1 else 0)) *
      y' (inl (.pBranch e t))) = -sgn * ((∑ e : L, if src e = k then y' (inl (.pBranch e t))
        else 0) - ∑ e : L, if dst e = k then y' (inl (.pBranch e t)) else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hStor : (∑ s : N_S, if storageBus s = k then y' (inl (.pdch s t)) - y' (inl (.pch s t))
      else 0) = (∑ s : N_S, if storageBus s = k then y' (inl (.pdch s t)) else 0) -
        ∑ s : N_S, if storageBus s = k then y' (inl (.pch s t)) else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hDel : (if k = rootBus then sgn else 0) * y' (inl (.deltaPsl t)) =
      sgn * (if k = rootBus then y' (inl (.deltaPsl t)) else 0) := by split_ifs <;> ring
  rw [sum_ite_scale (fun g ↦ genBus g = k) sgn, sum_ite_scale (fun s ↦ storageBus s = k) (-sgn),
    sum_ite_scale (fun s ↦ storageBus s = k) sgn, hBr, hStor, hDel]; dsimp only [sgn]; ring

private lemma powerA'_mulVec_eq13c (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (pos : Bool) (e : L)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.eq13c pos e t) = (if pos then (1 : ℝ) else -1) *
        (y' (inl (.pBranch e t)) - (1 / reactance e) *
          (y' (inl (.theta (src e) t)) - y' (inl (.theta (dst e) t)))) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_eq13c, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul, sum_ite_t_mul]; set sgn : ℝ := if pos then 1 else -1
  have hsplit : ∀ b : B, sgn * (-(1 / reactance e) * (if src e = b then 1 else 0) +
      (1 / reactance e) * (if dst e = b then 1 else 0)) * y' (inl (.theta b t)) =
      (if src e = b then -sgn * (1 / reactance e) * y' (inl (.theta b t)) else 0) +
      (if dst e = b then sgn * (1 / reactance e) * y' (inl (.theta b t)) else 0) :=
    fun b ↦ by by_cases hs : src e = b <;> by_cases hd : dst e = b <;> simp [hs, hd]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  dsimp only [sgn]; ring

private lemma powerA'_mulVec_eq15b (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (pos : Bool) (s : N_S)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.eq15b pos s t) = (if pos then (1 : ℝ) else -1) *
        (y' (inl (.soc s t)) - (if 0 < t.val then y' (inl (.soc s ⟨t.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩)) else 0) -
          (ΔT / E s) * y' (inl (.pch s t)) + (ΔT / E s) * y' (inl (.pdch s t))) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_eq15b, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul, sum_ite_and_mul, sum_ite_fst_mul]; set sgn : ℝ := if pos then 1 else -1
  set tp : Fin nT := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  by_cases h2 : 0 < t.val
  · have hs : ∀ t' : Fin nT, sgn * ((if t' = t then 1 else 0) - (if t' = tp then 1 else 0)) *
        y' (inl (.soc s t')) = (if t' = t then sgn * y' (inl (.soc s t')) else 0) -
        (if t' = tp then sgn * y' (inl (.soc s t')) else 0) := fun _ ↦ by split_ifs <;> ring
    simp only [h2, ↓reduceIte, hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    dsimp only [sgn, tp]; ring
  · simp only [h2, ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single t (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ t) h)]
    simp only [↓reduceIte, mul_one]; dsimp only [sgn]; ring

private lemma powerA'_mulVec_nonneg15c (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (ch : Bool) (s : N_S)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.nonneg15c ch s t) =
      if ch then y' (inl (.pch s t)) else y' (inl (.pdch s t)) := by
  rw [mulVec, dotProduct, sum_powerY']; cases ch
  · simp only [powerA'_nonneg15c, Bool.false_eq_true, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_and_mul, one_mul]
  · simp only [powerA'_nonneg15c, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_and_mul, one_mul]

private lemma powerA'_mulVec_unit15d (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u ch : Bool)
    (s : N_S) (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.unit15d u ch s t) = (if u then (-1 : ℝ) else 1) *
      (if ch then y' (powerProjμch (s, t)) else y' (powerProjμdch (s, t))) := by
  rw [mulVec, dotProduct, sum_powerY']; cases ch
  · simp only [powerA'_unit15d, Bool.false_eq_true, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [powerProjμdch_apply, sum_ite_and_mul]
  · simp only [powerA'_unit15d, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [powerProjμch_apply, sum_ite_and_mul]

private lemma powerA'_mulVec_eq11a (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (pos : Bool) (g : N_G)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.eq11a pos g t) = (if pos then (1 : ℝ) else -1) *
      (y' (inl (.pgReg g t)) - y' (inl (.pgPlus g t)) - y' (inl (.pgMinus g t))) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_eq11a, zero_mul, Finset.sum_const_zero, add_zero]
  repeat rw [sum_ite_and_mul]
  ring

private lemma powerA'_mulVec_bnd11b (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (g : N_G)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd11b u g t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pgReg g t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd11b, zero_mul, Finset.sum_const_zero, add_zero]
  rw [sum_ite_and_mul]

private lemma powerA'_mulVec_eq11c (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (pos : Bool) (i : N_DG)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.eq11c pos i t) = (if pos then (1 : ℝ) else -1) *
      (-y' (inl (.pdgPlus i t)) - y' (inl (.pdgMinus i t))) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_eq11c, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  repeat rw [sum_ite_and_mul]
  ring

private lemma powerA'_mulVec_bnd12a (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (g : N_G)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd12a u g t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pgPlus g t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd12a, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul]

private lemma powerA'_mulVec_bnd12b (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (g : N_G)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd12b u g t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pgMinus g t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd12b, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul]

private lemma powerA'_mulVec_bnd14a (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (e : L)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd14a u e t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pBranch e t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd14a, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul]

private lemma powerA'_mulVec_bnd15a (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (s : N_S)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd15a u s t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.soc s t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd15a, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_and_mul]

private lemma powerA'_mulVec_bnd15e (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (s : N_S)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd15e u s t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pch s t)) +
        (if u then PchMax s t else -PchMin s t) * y' (powerProjμch (s, t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd15e, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [powerProjμch_apply, sum_ite_and_mul, sum_ite_and_mul]

private lemma powerA'_mulVec_bnd15f (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (u : Bool) (s : N_S)
    (t : Fin nT) : (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax *ᵥ y') (.bnd15f u s t) =
      (if u then (-1 : ℝ) else 1) * y' (inl (.pdch s t)) +
        (if u then PdchMax s t else -PdchMin s t) * y' (powerProjμdch (s, t)) := by
  rw [mulVec, dotProduct, sum_powerY']
  simp only [powerA'_bnd15f, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [powerProjμdch_apply, sum_ite_and_mul, sum_ite_and_mul]

end MulVecHelpers

/-- Complete row-wise evaluation of `powerA' *ᵥ y' + poweraDG *ᵥ Pdg`. -/
theorem powerA'_mulVec_add_poweraDG_mulVec
    [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
    (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ)
    (r : PowerRow B L N_G N_DG N_S nT) :
    (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax *ᵥ y' +
        poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ Pdg) r =
      (match r with
      | .eq11a pos g t => (if pos then (1 : ℝ) else -1) *
          (y' (inl (.pgReg g t)) - y' (inl (.pgPlus g t)) - y' (inl (.pgMinus g t)))
      | .bnd11b u g t => (if u then (-1 : ℝ) else 1) * y' (inl (.pgReg g t))
      | .eq11c pos i t => (if pos then (1 : ℝ) else -1) *
          (Pdg (i, t) - y' (inl (.pdgPlus i t)) - y' (inl (.pdgMinus i t)))
      | .lb11d i t => Pdg (i, t)
      | .eq11e pos t => (if pos then (1 : ℝ) else -1) * (y' (inl (.deltaPsl t)) +
          (∑ g : N_G, (y' (inl (.pgPlus g t)) + y' (inl (.pgMinus g t)))) +
          (∑ i : N_DG, (y' (inl (.pdgPlus i t)) + y' (inl (.pdgMinus i t)))) +
          ∑ s : N_S, (y' (inl (.pdch s t)) - y' (inl (.pch s t))))
      | .bnd12a u g t => (if u then (-1 : ℝ) else 1) * y' (inl (.pgPlus g t))
      | .bnd12b u g t => (if u then (-1 : ℝ) else 1) * y' (inl (.pgMinus g t))
      | .lb12c i t => y' (inl (.pdgPlus i t)) | .ub12d i t => -y' (inl (.pdgMinus i t))
      | .eq13ab pos k t => (if pos then (1 : ℝ) else -1) *
          ((∑ g : N_G, if genBus g = k then y' (inl (.pgReg g t)) else 0) +
            (∑ i : N_DG, if dgBus i = k then Pdg (i, t) else 0) +
            (∑ s : N_S, if storageBus s = k then y' (inl (.pdch s t)) - y' (inl (.pch s t))
              else 0) + (if k = rootBus then y' (inl (.deltaPsl t)) else 0) -
            nodalNetOutflow src dst (fun e t' ↦ y' (inl (.pBranch e t'))) k t)
      | .eq13c pos e t => (if pos then (1 : ℝ) else -1) * (y' (inl (.pBranch e t)) -
          (1 / reactance e) * (y' (inl (.theta (src e) t)) - y' (inl (.theta (dst e) t))))
      | .bnd14a u e t => (if u then (-1 : ℝ) else 1) * y' (inl (.pBranch e t))
      | .bnd15a u s t => (if u then (-1 : ℝ) else 1) * y' (inl (.soc s t))
      | .eq15b pos s t => (if pos then (1 : ℝ) else -1) * (y' (inl (.soc s t)) - (if 0 < t.val then
          y' (inl (.soc s ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩)) else 0) -
          (ΔT / E s) * y' (inl (.pch s t)) + (ΔT / E s) * y' (inl (.pdch s t)))
      | .nonneg15c ch s t => if ch then y' (inl (.pch s t)) else y' (inl (.pdch s t))
      | .unit15d u ch s t => (if u then (-1 : ℝ) else 1) *
          (if ch then y' (powerProjμch (s, t)) else y' (powerProjμdch (s, t)))
      | .bnd15e u s t => (if u then (-1 : ℝ) else 1) * y' (inl (.pch s t)) +
          (if u then PchMax s t else -PchMin s t) * y' (powerProjμch (s, t))
      | .bnd15f u s t => (if u then (-1 : ℝ) else 1) * y' (inl (.pdch s t)) +
          (if u then PdchMax s t else -PdchMin s t) * y' (powerProjμdch (s, t))
      | .ub15g s t => -y' (powerProjμch (s, t)) - y' (powerProjμdch (s, t))) := by
  rw [Pi.add_apply, poweraDG_mulVec]; cases r with
  | eq11a pos g t => rw [powerA'_mulVec_eq11a, add_zero]
  | bnd11b u g t => rw [powerA'_mulVec_bnd11b, add_zero]
  | eq11c pos i t => rw [powerA'_mulVec_eq11c]; ring
  | eq11e p t => rw [powerA'_mulVec_eq11e, add_zero]
  | bnd12a u g t => rw [powerA'_mulVec_bnd12a, add_zero]
  | bnd12b u g t => rw [powerA'_mulVec_bnd12b, add_zero]
  | eq13ab p k t => rw [powerA'_mulVec_eq13ab]; ring
  | eq13c p e t => rw [powerA'_mulVec_eq13c, add_zero]
  | bnd14a u e t => rw [powerA'_mulVec_bnd14a, add_zero]
  | bnd15a u s t => rw [powerA'_mulVec_bnd15a, add_zero]
  | eq15b p s t => rw [powerA'_mulVec_eq15b, add_zero]
  | nonneg15c ch s t => rw [powerA'_mulVec_nonneg15c, add_zero]
  | unit15d u ch s t => rw [powerA'_mulVec_unit15d, add_zero]
  | bnd15e u s t => rw [powerA'_mulVec_bnd15e, add_zero]
  | bnd15f u s t => rw [powerA'_mulVec_bnd15f, add_zero]
  | lb11d _ _ =>
    rw [mulVec, dotProduct]
    simp only [powerA'_lb11d, zero_mul, Finset.sum_const_zero, zero_add]
  | lb12c _ _ =>
    rw [mulVec, dotProduct, sum_powerY']
    simp only [powerA'_lb12c, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_and_mul, one_mul]
  | ub12d _ _ =>
    rw [mulVec, dotProduct, sum_powerY']
    simp only [powerA'_ub12d, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_and_mul]; ring
  | ub15g _ _ =>
    rw [mulVec, dotProduct, sum_powerY']
    simp only [powerA'_ub15g, zero_mul, Finset.sum_const_zero, zero_add]
    rw [powerProjμch_apply, powerProjμdch_apply, sum_ite_and_mul, sum_ite_and_mul]; ring

end MulVecEvaluation

end Papers.arxiv_2302_13962
