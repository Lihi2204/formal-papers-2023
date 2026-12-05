module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam Stability For A Type Of Discrete Hill Equation", arXiv:2303.10072,
   https://arxiv.org/abs/2303.10072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Mesh, Forward Difference Operators, and Hyers-Ulam Stability Definitions

Core definitions for the uniformly discrete set $\mathcal{H} = \{0, h, 2h, 3h, \ldots\}$ with
step size $h > 0$, forward $h$-difference operators $\Delta_h, \Delta_h^2, \Delta_h^3$, the discrete
exponential function $e_\lambda(t)$, $n$-cycle periodic coefficients, the cyclic product sums
$S_k(\lambda)$ and stability constant $K_0(\lambda)$, and Hyers-Ulam stability predicates for
first-order, second-order Hill-type, and third-order $h$-difference equations.

## Main declarations
- `Papers.arxiv_2303_10072.meshSet`: the discrete lattice $\mathcal{H} = \{k h \mid k \in
  \mathbb{N}\}$.
- `Papers.arxiv_2303_10072.meshPoint`: canonical lattice point $k h \in \mathcal{H}$ for
  $k \in \mathbb{N}$.
- `Papers.arxiv_2303_10072.fwdDiff`, `fwdDiff2`, `fwdDiff3`: forward $h$-difference operators.
- `Papers.arxiv_2303_10072.discreteExp`: discrete exponential function $e_\lambda(t)$.
- `Papers.arxiv_2303_10072.IsNCycle`: $n$-cycle periodic coefficient condition on $\mathcal{H}$.
- `Papers.arxiv_2303_10072.cycleSum`, `hyersUlamConst0`: cyclic sums $S_k$ and stability
  constant $K_0$.
- `Papers.arxiv_2303_10072.IsFirstOrderHomHUS`, `IsFirstOrderNonhomHUS`,
  `IsDiscreteHillHomHUS`, `IsDiscreteHillNonhomHUS`: Hyers-Ulam stability predicates on
  $\mathcal{H}$.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072v1`),
  Sections 2 and 3, Eqs. (2.1)–(3.3) and Definitions 2.1, 2.4, and 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- The uniformly discrete mesh $\mathcal{H} = \{0, h, 2h, 3h, \ldots\} \subset \mathbb{R}$. -/
def meshSet (h : ℝ) : Set ℝ :=
  Set.range (fun k : ℕ => (k : ℝ) * h)

theorem meshSet_def (h : ℝ) :
    meshSet h = Set.range (fun k : ℕ => (k : ℝ) * h) :=
  rfl

/-- The $k$-th lattice point $k h$ in `meshSet h`. -/
def meshPoint (h : ℝ) (k : ℕ) : meshSet h :=
  ⟨(k : ℝ) * h, ⟨k, rfl⟩⟩

@[simp]
theorem meshPoint_coe (h : ℝ) (k : ℕ) :
    ((meshPoint h k : meshSet h) : ℝ) = (k : ℝ) * h :=
  rfl

/-- Every point `t : meshSet h` has a canonical natural-number index `k` with `t = k * h`. -/
def meshIndex (h : ℝ) (t : meshSet h) : ℕ :=
  Classical.choose t.2

theorem meshIndex_spec (h : ℝ) (t : meshSet h) :
    (meshIndex h t : ℝ) * h = (t : ℝ) :=
  Classical.choose_spec t.2

@[simp]
theorem meshPoint_meshIndex (h : ℝ) (t : meshSet h) :
    meshPoint h (meshIndex h t) = t := by
  ext
  exact meshIndex_spec h t

@[simp]
theorem meshIndex_meshPoint {h : ℝ} (hh : 0 < h) (k : ℕ) :
    meshIndex h (meshPoint h k) = k := by
  have h1 : ((meshIndex h (meshPoint h k) : ℕ) : ℝ) * h = (k : ℝ) * h :=
    meshIndex_spec h (meshPoint h k)
  exact Nat.cast_injective (mul_right_cancel₀ hh.ne' h1)

theorem meshPoint_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (meshPoint h) := by
  intro a b hab
  have h1 : (a : ℝ) * h = (b : ℝ) * h := congrArg Subtype.val hab
  exact Nat.cast_injective (mul_right_cancel₀ hh.ne' h1)

/-- Forward step $t \mapsto t + h$ on `meshSet h`. -/
def stepMesh (h : ℝ) (t : meshSet h) : meshSet h :=
  ⟨(t : ℝ) + h, by
    rcases t.2 with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp only at hk
    rw [← hk]
    push_cast
    ring⟩

@[simp]
theorem stepMesh_coe (h : ℝ) (t : meshSet h) :
    ((stepMesh h t : meshSet h) : ℝ) = (t : ℝ) + h :=
  rfl

@[simp]
theorem stepMesh_meshPoint (h : ℝ) (k : ℕ) :
    stepMesh h (meshPoint h k) = meshPoint h (k + 1) := by
  ext
  simp only [stepMesh_coe, meshPoint_coe, Nat.cast_add, Nat.cast_one]
  ring

/-- The forward $h$-difference operator $\Delta_h x(t) = (x(t + h) - x(t)) / h$ on
$\mathcal{H}$. -/
def fwdDiff (h : ℝ) (x : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  (x (stepMesh h t) - x t) / h

theorem fwdDiff_def (h : ℝ) (x : meshSet h → ℝ) (t : meshSet h) :
    fwdDiff h x t = (x (stepMesh h t) - x t) / h :=
  rfl

@[simp]
theorem fwdDiff_meshPoint (h : ℝ) (x : meshSet h → ℝ) (k : ℕ) :
    fwdDiff h x (meshPoint h k) = (x (meshPoint h (k + 1)) - x (meshPoint h k)) / h := by
  simp only [fwdDiff_def, stepMesh_meshPoint]

/-- The second-order forward $h$-difference operator $\Delta_h^2 y = \Delta_h(\Delta_h y)$. -/
def fwdDiff2 (h : ℝ) (y : meshSet h → ℝ) : meshSet h → ℝ :=
  fwdDiff h (fwdDiff h y)

theorem fwdDiff2_def (h : ℝ) (y : meshSet h → ℝ) (t : meshSet h) :
    fwdDiff2 h y t = fwdDiff h (fwdDiff h y) t :=
  rfl

/-- The third-order forward $h$-difference operator $\Delta_h^3 y = \Delta_h(\Delta_h^2 y)$. -/
def fwdDiff3 (h : ℝ) (y : meshSet h → ℝ) : meshSet h → ℝ :=
  fwdDiff h (fwdDiff2 h y)

theorem fwdDiff3_def (h : ℝ) (y : meshSet h → ℝ) (t : meshSet h) :
    fwdDiff3 h y t = fwdDiff h (fwdDiff2 h y) t :=
  rfl

/-- Indexed discrete exponential $e_\lambda(m h) = \prod_{k=0}^{m-1} (1 + h \lambda(k h))$. -/
def discreteExpAt (h : ℝ) (lam : meshSet h → ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, (1 + h * lam (meshPoint h k))

theorem discreteExpAt_def (h : ℝ) (lam : meshSet h → ℝ) (m : ℕ) :
    discreteExpAt h lam m = ∏ k ∈ Finset.range m, (1 + h * lam (meshPoint h k)) :=
  rfl

@[simp]
theorem discreteExpAt_zero (h : ℝ) (lam : meshSet h → ℝ) :
    discreteExpAt h lam 0 = 1 := by
  simp [discreteExpAt]

@[simp]
theorem discreteExpAt_succ (h : ℝ) (lam : meshSet h → ℝ) (m : ℕ) :
    discreteExpAt h lam (m + 1) =
      (1 + h * lam (meshPoint h m)) * discreteExpAt h lam m := by
  simp [discreteExpAt, Finset.prod_range_succ, mul_comm]

/-- The discrete exponential function $e_\lambda(t)$ on $\mathcal{H}$. -/
def discreteExp (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  discreteExpAt h lam (meshIndex h t)

theorem discreteExp_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    discreteExp h lam t = discreteExpAt h lam (meshIndex h t) :=
  rfl

@[simp]
theorem discreteExp_meshPoint {h : ℝ} (hh : 0 < h) (lam : meshSet h → ℝ) (m : ℕ) :
    discreteExp h lam (meshPoint h m) = discreteExpAt h lam m := by
  simp [discreteExp, meshIndex_meshPoint hh]

theorem discreteExp_zero {h : ℝ} (hh : 0 < h) (lam : meshSet h → ℝ) :
    discreteExp h lam (meshPoint h 0) = 1 := by
  simp [hh]

theorem discreteExp_step {h : ℝ} (hh : 0 < h) (lam : meshSet h → ℝ) (t : meshSet h) :
    discreteExp h lam (stepMesh h t) = (1 + h * lam t) * discreteExp h lam t := by
  rcases t.2 with ⟨m, hm⟩
  have ht : t = meshPoint h m := Subtype.ext hm.symm
  subst ht
  simp [hh]

/-- The discrete exponential $e_\lambda$ solves $\Delta_h x(t) - \lambda(t) x(t) = 0$ on
$\mathcal{H}$. -/
theorem fwdDiff_discreteExp {h : ℝ} (hh : 0 < h) (lam : meshSet h → ℝ) (t : meshSet h) :
    fwdDiff h (discreteExp h lam) t - lam t * discreteExp h lam t = 0 := by
  rw [fwdDiff_def, discreteExp_step hh]
  field_simp [hh.ne']
  ring

/-- A coefficient function $\lambda : \mathcal{H} \to \mathbb{R}$ is an $n$-cycle generated by
$c_0, \ldots, c_{n-1} \in \mathbb{R}$ ($n \ge 1$) if $\lambda(k h) = c_{k \bmod n}$ for all
$k$. -/
def IsNCycle (h : ℝ) (n : ℕ) (lam : meshSet h → ℝ) (c : Fin n → ℝ) : Prop :=
  0 < n ∧ ∀ (k : ℕ) (hk : 0 < n), lam (meshPoint h k) = c ⟨k % n, Nat.mod_lt k hk⟩

theorem isNCycle_def (h : ℝ) (n : ℕ) (lam : meshSet h → ℝ) (c : Fin n → ℝ) :
    IsNCycle h n lam c ↔
      0 < n ∧ ∀ (k : ℕ) (hk : 0 < n), lam (meshPoint h k) = c ⟨k % n, Nat.mod_lt k hk⟩ :=
  Iff.rfl

theorem IsNCycle.neg {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) :
    IsNCycle h n (fun t => -lam t) (fun i => -c i) := by
  refine ⟨hlam.1, fun k hk => ?_⟩
  simp [hlam.2 k hk]

/-- Cyclic left shift of a tuple `c : Fin n → ℝ`. -/
def shiftCycle (n : ℕ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  c ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

theorem shiftCycle_def (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    shiftCycle n c i =
      c ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩ :=
  rfl

theorem IsNCycle.shift {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) :
    IsNCycle h n (fun t => lam (stepMesh h t)) (shiftCycle n c) := by
  refine ⟨hlam.1, fun k hk => ?_⟩
  dsimp only
  rw [stepMesh_meshPoint, hlam.2 (k + 1) hk, shiftCycle_def]
  congr 1
  ext
  simp [Nat.add_mod]

/-- One-period product $\prod_{j=0}^{n-1} (1 + h c_j)$ for an $n$-tuple $c$. -/
def cycleProd (h : ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, (1 + h * c j)

theorem cycleProd_def (h : ℝ) (n : ℕ) (c : Fin n → ℝ) :
    cycleProd h n c = ∏ j : Fin n, (1 + h * c j) :=
  rfl

theorem discreteExpAt_period {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) :
    discreteExpAt h lam n = cycleProd h n c := by
  rw [discreteExpAt_def, cycleProd_def, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hlam.2 j.1 hlam.1]
  congr 3
  ext
  exact Nat.mod_eq_of_lt j.2

private def shiftEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hi : i.1 < n := i.2
    have hsum : i.1 + 1 + (n - 1) = i.1 + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hi : i.1 < n := i.2
    have hsum : i.1 + (n - 1) + 1 = i.1 + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycleProd_shiftCycle (h : ℝ) (n : ℕ) (c : Fin n → ℝ) :
    cycleProd h n (shiftCycle n c) = cycleProd h n c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cycleProd]
  · rw [cycleProd_def, cycleProd_def]
    refine Fintype.prod_bijective (shiftEquiv n hn) (shiftEquiv n hn).bijective _ _ fun i => ?_
    rfl

/-- Cyclic partial-product sum $S_k(\lambda)$ for $k \in \{0, \ldots, n-1\}$. -/
def cycleSum (h : ℝ) (n : ℕ) (c : Fin n → ℝ) (k : Fin n) : ℝ :=
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
  ∑ j ∈ Finset.range n,
    (1 / ∏ m ∈ Finset.range (j + 1), |1 + h * c ⟨(k.1 + m) % n, Nat.mod_lt _ hn⟩|)

theorem cycleSum_def (h : ℝ) (n : ℕ) (c : Fin n → ℝ) (k : Fin n) :
    cycleSum h n c k =
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
      ∑ j ∈ Finset.range n,
        (1 / ∏ m ∈ Finset.range (j + 1), |1 + h * c ⟨(k.1 + m) % n, Nat.mod_lt _ hn⟩|) :=
  rfl

/-- Maximum cyclic sum $\max \{S_0(\lambda), \ldots, S_{n-1}(\lambda)\}$ for $n \ge 1$. -/
def maxCycleSum (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) : ℝ :=
  (Finset.univ.image (cycleSum h n c)).max'
    (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))

theorem maxCycleSum_def (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) :
    maxCycleSum h n hn c =
      (Finset.univ.image (cycleSum h n c)).max'
        (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)) :=
  rfl

theorem maxCycleSum_shiftCycle (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) :
    maxCycleSum h n hn (shiftCycle n c) = maxCycleSum h n hn c := by
  let e := shiftEquiv n hn
  rw [maxCycleSum_def, maxCycleSum_def]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨e i, ?_⟩
    rw [cycleSum_def, cycleSum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (1 / ·) (Finset.prod_congr rfl fun m _ => ?_)
    rw [shiftCycle_def]
    refine congrArg (fun idx => |1 + h * c idx|) ?_
    ext
    dsimp [e, shiftEquiv]
    rw [Nat.add_mod ((i.1 + 1) % n) m, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i.1 + m) % n) 1, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    ac_rfl
  · rintro ⟨i, rfl⟩
    refine ⟨e.symm i, ?_⟩
    rw [cycleSum_def, cycleSum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (1 / ·) (Finset.prod_congr rfl fun m _ => ?_)
    rw [shiftCycle_def]
    refine congrArg (fun idx => |1 + h * c idx|) ?_
    ext
    dsimp [e, shiftEquiv]
    have hi : i.1 < n := i.2
    rw [Nat.add_mod (((i.1 + (n - 1)) % n + m) % n) 1, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc ((i.1 + (n - 1)) % n), Nat.add_mod ((i.1 + (n - 1)) % n), Nat.mod_mod,
      ← Nat.add_mod]
    have hsum : i.1 + (n - 1) + (m + 1) = i.1 + m + n := by omega
    rw [hsum, Nat.add_mod_right]

/-- The Hyers-Ulam stability constant
$K_0(\lambda) = \frac{h |e_\lambda(nh)|}{|1 - |e_\lambda(nh)||} \max_k S_k(\lambda)$. -/
def hyersUlamConst0 (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) : ℝ :=
  h * |cycleProd h n c| / |1 - (|cycleProd h n c|)| * maxCycleSum h n hn c

theorem hyersUlamConst0_def (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) :
    hyersUlamConst0 h n hn c =
      h * |cycleProd h n c| / |1 - (|cycleProd h n c|)| * maxCycleSum h n hn c :=
  rfl

theorem hyersUlamConst0_shiftCycle (h : ℝ) (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ) :
    hyersUlamConst0 h n hn (shiftCycle n c) = hyersUlamConst0 h n hn c := by
  rw [hyersUlamConst0_def, hyersUlamConst0_def, cycleProd_shiftCycle, maxCycleSum_shiftCycle]

/-- `K` is a Hyers-Ulam stability constant for $\Delta_h x(t) - \lambda(t) x(t) = 0$ on
$\mathcal{H}$. -/
def IsFirstOrderHomHUSConst (h : ℝ) (lam : meshSet h → ℝ) (K : ℝ) : Prop :=
  0 < K ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (ψ : meshSet h → ℝ),
      (∀ t : meshSet h, |fwdDiff h ψ t - lam t * ψ t| ≤ ε) →
      ∃ x : meshSet h → ℝ,
        (∀ t : meshSet h, fwdDiff h x t - lam t * x t = 0) ∧
        (∀ t : meshSet h, |ψ t - x t| ≤ K * ε)

/-- Hyers-Ulam stability of the first-order homogeneous equation
$\Delta_h x(t) - \lambda(t) x(t) = 0$ on $\mathcal{H}$. -/
def IsFirstOrderHomHUS (h : ℝ) (lam : meshSet h → ℝ) : Prop :=
  ∃ K : ℝ, IsFirstOrderHomHUSConst h lam K

/-- `L` is a Hyers-Ulam stability constant for $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on
$\mathcal{H}$. -/
def IsFirstOrderNonhomHUSConst (h : ℝ) (lam f : meshSet h → ℝ) (L : ℝ) : Prop :=
  0 < L ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (η : meshSet h → ℝ),
      (∀ t : meshSet h, |fwdDiff h η t + lam t * η t - f t| ≤ ε) →
      ∃ y : meshSet h → ℝ,
        (∀ t : meshSet h, fwdDiff h y t + lam t * y t = f t) ∧
        (∀ t : meshSet h, |η t - y t| ≤ L * ε)

/-- Hyers-Ulam stability of the first-order non-homogeneous equation
$\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$. -/
def IsFirstOrderNonhomHUS (h : ℝ) (lam f : meshSet h → ℝ) : Prop :=
  ∃ L : ℝ, IsFirstOrderNonhomHUSConst h lam f L

/-- The discrete Hill-type operator
$\Delta_h^2 y(t) + [\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)] y(t)$ on $\mathcal{H}$. -/
def discreteHillOp (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff2 h y t + (fwdDiff h lam t - lam t * lam (stepMesh h t)) * y t

theorem discreteHillOp_def (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) :
    discreteHillOp h lam y t =
      fwdDiff2 h y t + (fwdDiff h lam t - lam t * lam (stepMesh h t)) * y t :=
  rfl

/-- `K` is a Hyers-Ulam stability constant for the homogeneous discrete Hill equation on
$\mathcal{H}$. -/
def IsDiscreteHillHomHUSConst (h : ℝ) (lam : meshSet h → ℝ) (K : ℝ) : Prop :=
  0 < K ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (ξ : meshSet h → ℝ),
      (∀ t : meshSet h, |discreteHillOp h lam ξ t| ≤ ε) →
      ∃ y : meshSet h → ℝ,
        (∀ t : meshSet h, discreteHillOp h lam y t = 0) ∧
        (∀ t : meshSet h, |ξ t - y t| ≤ K * ε)

/-- Hyers-Ulam stability of the homogeneous discrete Hill equation on $\mathcal{H}$. -/
def IsDiscreteHillHomHUS (h : ℝ) (lam : meshSet h → ℝ) : Prop :=
  ∃ K : ℝ, IsDiscreteHillHomHUSConst h lam K

/-- `L` is a Hyers-Ulam stability constant for the non-homogeneous discrete Hill equation on
$\mathcal{H}$. -/
def IsDiscreteHillNonhomHUSConst (h : ℝ) (lam f : meshSet h → ℝ) (L : ℝ) : Prop :=
  0 < L ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (ξ : meshSet h → ℝ),
      (∀ t : meshSet h, |discreteHillOp h lam ξ t - f t| ≤ ε) →
      ∃ y : meshSet h → ℝ,
        (∀ t : meshSet h, discreteHillOp h lam y t = f t) ∧
        (∀ t : meshSet h, |ξ t - y t| ≤ L * ε)

/-- Hyers-Ulam stability of the non-homogeneous discrete Hill equation on $\mathcal{H}$. -/
def IsDiscreteHillNonhomHUS (h : ℝ) (lam f : meshSet h → ℝ) : Prop :=
  ∃ L : ℝ, IsDiscreteHillNonhomHUSConst h lam f L

end

end Papers.arxiv_2303_10072
