/-
  ReflectionPositivityCore.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of core algebraic,
  combinatorial, and reflection-positivity identities for:
    "Reflection Positivity and Exact Gap Certificates from Forgotten Quantum Order" (v2)
  Author: Lluis Eriksson
  License: MIT
-/

namespace ReflectionPositivityCore

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega


/-! ## Section 1: Exact Site and Link Reflection Positivity over Z -/

/-- Exact integer polynomial evaluation ∑_{p=0}^{n-1} c_p * v^p. -/
def polyEvalInt (coeffs : List Int) (v : Int) : Int :=
  match coeffs with
  | [] => 0
  | c :: cs => c + v * polyEvalInt cs v

/-- Helper: weighted linear sum ∑_k c_k v^(base + k) = v^base * polyEvalInt coeffs v. -/
def shiftedEval (coeffs : List Int) (v : Int) (base : Nat) : Int :=
  match coeffs with
  | [] => 0
  | c :: cs => c * v ^ base + shiftedEval cs v (base + 1)

/-- Exact site-reflection double sum ∑_{p,q} c_p c_q v^(p+q). -/
def siteInner (coeffs : List Int) (v cp : Int) (p q : Nat) : Int :=
  match coeffs with
  | [] => 0
  | cq :: restY => cp * cq * (v ^ (p + q)) + siteInner restY v cp p (q + 1)

def siteOuter (xs coeffs : List Int) (v : Int) (p : Nat) : Int :=
  match xs with
  | [] => 0
  | cp :: rest => siteInner coeffs v cp p 0 + siteOuter rest coeffs v (p + 1)

def siteDoubleSum (coeffs : List Int) (v : Int) : Int :=
  siteOuter coeffs coeffs v 0

/-- Exact link-reflection double sum ∑_{p,q} c_p c_q v^(p+q+1). -/
def linkInner (coeffs : List Int) (v cp : Int) (p q : Nat) : Int :=
  match coeffs with
  | [] => 0
  | cq :: restY => cp * cq * (v ^ (p + q + 1)) + linkInner restY v cp p (q + 1)

def linkOuter (xs coeffs : List Int) (v : Int) (p : Nat) : Int :=
  match xs with
  | [] => 0
  | cp :: rest => linkInner coeffs v cp p 0 + linkOuter rest coeffs v (p + 1)

def linkDoubleSum (coeffs : List Int) (v : Int) : Int :=
  linkOuter coeffs coeffs v 0

theorem shiftedEval_eq (coeffs : List Int) (v : Int) (base : Nat) :
    shiftedEval coeffs v base = v ^ base * polyEvalInt coeffs v := by
  induction coeffs generalizing base with
  | nil => simp [shiftedEval, polyEvalInt]
  | cons c cs ih =>
    simp only [shiftedEval, polyEvalInt, ih (base + 1), Int.mul_add]
    have hpow : v ^ (base + 1) = v ^ base * v := Int.pow_succ v base
    rw [hpow]
    have h1 : c * v ^ base = v ^ base * c := Int.mul_comm c (v ^ base)
    have h2 : v ^ base * v * polyEvalInt cs v = v ^ base * (v * polyEvalInt cs v) :=
      Int.mul_assoc (v ^ base) v (polyEvalInt cs v)
    rw [h1, h2]

theorem siteInner_eq (coeffs : List Int) (v cp : Int) (p q : Nat) :
    siteInner coeffs v cp p q = cp * shiftedEval coeffs v (p + q) := by
  induction coeffs generalizing q with
  | nil => simp [siteInner, shiftedEval]
  | cons cq restY ih =>
    simp only [siteInner, shiftedEval, ih (q + 1)]
    have hexp : p + (q + 1) = p + q + 1 := by omega
    rw [hexp, Int.mul_add, Int.mul_assoc]

theorem siteOuter_eq (xs coeffs : List Int) (v : Int) (p : Nat) :
    siteOuter xs coeffs v p = shiftedEval xs v p * polyEvalInt coeffs v := by
  induction xs generalizing p with
  | nil => simp [siteOuter, shiftedEval]
  | cons cp rest ih =>
    simp only [siteOuter, shiftedEval, siteInner_eq, Nat.add_zero, shiftedEval_eq, ih (p + 1)]
    grind

/-- Corollary 3.2 (site reflection identity):
    ∑_{p,q} c_p c_q v^(p+q) = (∑ c_p v^p)^2 ≥ 0. -/
theorem site_reflection_identity (coeffs : List Int) (v : Int) :
    siteDoubleSum coeffs v = polyEvalInt coeffs v * polyEvalInt coeffs v := by
  unfold siteDoubleSum
  rw [siteOuter_eq, shiftedEval_eq, Int.pow_zero, Int.one_mul]

theorem site_reflection_nonneg (coeffs : List Int) (v : Int) :
    0 ≤ siteDoubleSum coeffs v := by
  rw [site_reflection_identity]
  exact sq_nonneg (polyEvalInt coeffs v)

theorem linkInner_eq (coeffs : List Int) (v cp : Int) (p q : Nat) :
    linkInner coeffs v cp p q = cp * shiftedEval coeffs v (p + q + 1) := by
  induction coeffs generalizing q with
  | nil => simp [linkInner, shiftedEval]
  | cons cq restY ih =>
    simp only [linkInner, shiftedEval, ih (q + 1)]
    have hexp : p + (q + 1) + 1 = p + q + 1 + 1 := by omega
    rw [hexp, Int.mul_add, Int.mul_assoc]

theorem linkOuter_eq (xs coeffs : List Int) (v : Int) (p : Nat) :
    linkOuter xs coeffs v p = shiftedEval xs v p * (v * polyEvalInt coeffs v) := by
  induction xs generalizing p with
  | nil => simp [linkOuter, shiftedEval]
  | cons cp rest ih =>
    simp only [linkOuter, shiftedEval, linkInner_eq, Nat.add_zero, shiftedEval_eq, ih (p + 1)]
    grind

/-- Corollary 3.2 (link reflection identity):
    ∑_{p,q} c_p c_q v^(p+q+1) = v * (∑ c_p v^p)^2, hence ≥ 0 whenever v ≥ 0. -/
theorem link_reflection_identity (coeffs : List Int) (v : Int) :
    linkDoubleSum coeffs v = v * (polyEvalInt coeffs v * polyEvalInt coeffs v) := by
  unfold linkDoubleSum
  rw [linkOuter_eq, shiftedEval_eq, Int.pow_zero, Int.one_mul]
  rw [← Int.mul_assoc, Int.mul_comm (polyEvalInt coeffs v) v, Int.mul_assoc]

theorem link_reflection_nonneg (coeffs : List Int) (v : Int) (hv : 0 ≤ v) :
    0 ≤ linkDoubleSum coeffs v := by
  rw [link_reflection_identity]
  exact Int.mul_nonneg hv (sq_nonneg (polyEvalInt coeffs v))

/-! ## Section 2: Uniform Permutation Covariance & Central-Balance Reduction -/

def posOf (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x == a then 0 else 1 + posOf a xs

def orderSign (σ : List Nat) (a b : Nat) : Int :=
  if a == b then 0 else if posOf a σ < posOf b σ then 1 else -1

def permsS3 : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def permsS4 : List (List Nat) :=
  [ [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
    [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
    [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0] ]

/-- Proposition 4.1: overlapping-triple covariance on S_3.
    E[ε(a,b)ε(a,c)] = 2/6 = 1/3 and E[ε(a,b)ε(b,c)] = -2/6 = -1/3. -/
theorem uniform_triple_cov_same_first :
    (permsS3.foldl (fun acc σ => acc + orderSign σ 0 1 * orderSign σ 0 2) 0) = 2 := by
  decide

theorem uniform_triple_cov_chain :
    (permsS3.foldl (fun acc σ => acc + orderSign σ 0 1 * orderSign σ 1 2) 0) = -2 := by
  decide

theorem uniform_disjoint_cov_zero :
    (permsS4.foldl (fun acc σ => acc + orderSign σ 0 1 * orderSign σ 2 3) 0) = 0 := by
  decide

/-- Noncommutative bilinear reduction on S_4 under central balance ∑_{c ≠ a} C_{ac} = 0.
    Basis: e0 = C_{01}, e1 = C_{02}, e2 = C_{12}, with C_{03} = -e0 - e1, C_{13} = e0 - e2,
    C_{23} = e1 + e2. Each ordered pair (e_i, e_j) is matched independently, so no commutativity
    between ad_{C_{jk}} and ad_{C_{pq}} is assumed. -/
def coeffH (σ : List Nat) : Int × Int × Int :=
  let s01 := orderSign σ 0 1
  let s02 := orderSign σ 0 2
  let s03 := orderSign σ 0 3
  let s12 := orderSign σ 1 2
  let s13 := orderSign σ 1 3
  let s23 := orderSign σ 2 3
  (s01 - s03 + s13, s02 - s03 + s23, s12 - s13 + s23)

def gramEntry (i j : Nat) : Int :=
  permsS4.foldl (fun acc σ =>
    let (c0, c1, c2) := coeffH σ
    let ci := if i == 0 then c0 else if i == 1 then c1 else c2
    let cj := if j == 0 then c0 else if j == 1 then c1 else c2
    acc + ci * cj) 0

def targetEntry (i j : Nat) : Int :=
  if i == j then 24
  else if (i == 0 && j == 2) || (i == 2 && j == 0) then -8
  else 8

theorem s4_noncomm_central_balance_reduction :
    (List.range 3).all (fun i =>
      (List.range 3).all (fun j => gramEntry i j == targetEntry i j)) = true := by
  decide

/-- Theorem 4.2 constant: (4S)^6 / (4 * 720) = (64/45) S^6. -/
theorem sixth_order_remainder_constant : 4 ^ 6 * 45 = 4 * 720 * 64 := by
  decide

/-- Corollary 8.3 (Integer-step squaring equivalence on nonnegative spectra):
    For v ≥ 0 and θ ≥ 0, v ≤ θ ↔ v^2 ≤ θ^2. -/
theorem nonneg_le_iff_sq_le (v θ : Int) (hv : 0 ≤ v) (hθ : 0 ≤ θ) :
    v ≤ θ ↔ v * v ≤ θ * θ := by
  constructor
  · intro h
    have h1 : v * v ≤ v * θ := Int.mul_le_mul_of_nonneg_left h hv
    have h2 : v * θ ≤ θ * θ := Int.mul_le_mul_of_nonneg_right h hθ
    exact Int.le_trans h1 h2
  · intro hsq
    by_cases h : v ≤ θ
    · exact h
    · have hgt : θ < v := Int.lt_of_not_ge h
      have h1 : θ * θ ≤ θ * v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hθ
      have h2 : θ * v < v * v := Int.mul_lt_mul_of_pos_right hgt (by omega)
      have h3 : θ * θ < v * v := Int.lt_of_le_of_lt h1 h2
      omega

end ReflectionPositivityCore
