/-
  HausdorffCertificates.lean
  Standalone zero-Mathlib Lean 4.36.0 machine-checked proof of:
    - Theorem 6.1: Finite-depth Hausdorff localizer quadratic form identities (39)-(40),
      sufficiency (0 ≤ v_a ≤ θ ⇒ S_N ≥ 0, U_N^θ ≥ 0), and Lagrange witness necessity
    - Section 7: Exact four-kick rational curvature-frame matrix G, spectrum {10/3, 10/3, 16/3},
      exact resolvent moments b_0..b_4 at x_0 = 2, positive semidefiniteness of U_1^{3/8}
      (rank-1 Cholesky/sum-of-squares factorization with det = 0), and exact refutation
      q^T U_1^{1/3} q = -1/64 < 0 for claimed gap c = 4 with q = (-8/3, 88/9)
    - Section 10 (Limitation 6): Nonnormal Jordan-block counterexample A_M = [[1, M], [0, 1]]
      has resolvent traces independent of M for every shift x_0 and every power n
  Author: Lluis Eriksson
  License: MIT
-/

namespace HausdorffCertificates

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega


/-! ## Section 1: General Hausdorff Localizer Quadratic Forms (Theorem 6.1) -/

/-- Exact integer polynomial evaluation q(v) = ∑ q_k v^k. -/
def polyEval (qs : List Int) (v : Int) : Int :=
  match qs with
  | [] => 0
  | c :: cs => c + v * polyEval cs v

def shiftedEval (qs : List Int) (v : Int) (base : Nat) : Int :=
  match qs with
  | [] => 0
  | c :: cs => c * v ^ base + shiftedEval cs v (base + 1)

theorem shiftedEval_eq (qs : List Int) (v : Int) (base : Nat) :
    shiftedEval qs v base = v ^ base * polyEval qs v := by
  induction qs generalizing base with
  | nil => simp [shiftedEval, polyEval]
  | cons c cs ih =>
    simp only [shiftedEval, polyEval, ih (base + 1), Int.mul_add]
    rw [Int.pow_succ, Int.mul_comm c (v ^ base), Int.mul_assoc]

/-- Moment m_n = ∑_{(v,w) ∈ atoms} w * v^n. -/
def moment (atoms : List (Int × Int)) (n : Nat) : Int :=
  match atoms with
  | [] => 0
  | (v, w) :: rest => w * v ^ n + moment rest n

/-- Shifted Hankel quadratic form q^T S q = ∑_{i,j} q_i q_j m_{i+j+1}. -/
def hankelInner (m : Nat → Int) (qs : List Int) (qi : Int) (i j : Nat) : Int :=
  match qs with
  | [] => 0
  | qj :: rest => qi * qj * m (i + j) + hankelInner m rest qi i (j + 1)

def hankelOuter (m : Nat → Int) (xs qs : List Int) (i : Nat) : Int :=
  match xs with
  | [] => 0
  | qi :: rest => hankelInner m qs qi i 0 + hankelOuter m rest qs (i + 1)

def quadForm (m : Nat → Int) (qs : List Int) : Int :=
  hankelOuter m qs qs 0

/-- Atom-by-atom expansion of the quadratic form for a single atom (v, w) with shift d. -/
def singleAtomQuad (v w : Int) (d : Nat) (qs : List Int) : Int :=
  quadForm (fun k => w * v ^ (k + d)) qs

theorem hankelInner_single (v w qi : Int) (d i j : Nat) (qs : List Int) :
    hankelInner (fun k => w * v ^ (k + d)) qs qi i j
      = w * qi * shiftedEval qs v (i + j + d) := by
  induction qs generalizing j with
  | nil => simp [hankelInner, shiftedEval]
  | cons qj rest ih =>
    simp only [hankelInner, shiftedEval, ih (j + 1)]
    have hexp : i + (j + 1) + d = i + j + d + 1 := by omega
    rw [hexp]
    grind

theorem hankelOuter_single (v w : Int) (d i : Nat) (xs qs : List Int) :
    hankelOuter (fun k => w * v ^ (k + d)) xs qs i
      = w * (v ^ d * shiftedEval xs v i * polyEval qs v) := by
  induction xs generalizing i with
  | nil => simp [hankelOuter, shiftedEval]
  | cons qi rest ih =>
    simp only [hankelOuter, shiftedEval, hankelInner_single, Nat.add_zero, shiftedEval_eq, ih (i + 1)]
    have hpow : v ^ (i + d) = v ^ i * v ^ d := Int.pow_add v i d
    rw [hpow]
    grind

theorem singleAtomQuad_eq (v w : Int) (d : Nat) (qs : List Int) :
    singleAtomQuad v w d qs = w * v ^ d * (polyEval qs v * polyEval qs v) := by
  unfold singleAtomQuad quadForm
  rw [hankelOuter_single, shiftedEval_eq, Int.pow_zero, Int.one_mul]
  grind

theorem hankelInner_add (m1 m2 : Nat → Int) (qs : List Int) (qi : Int) (i j : Nat) :
    hankelInner (fun k => m1 k + m2 k) qs qi i j
      = hankelInner m1 qs qi i j + hankelInner m2 qs qi i j := by
  induction qs generalizing j with
  | nil => simp [hankelInner]
  | cons qj rest ih =>
    simp only [hankelInner, ih (j + 1)]
    grind

theorem hankelOuter_add (m1 m2 : Nat → Int) (xs qs : List Int) (i : Nat) :
    hankelOuter (fun k => m1 k + m2 k) xs qs i
      = hankelOuter m1 xs qs i + hankelOuter m2 xs qs i := by
  induction xs generalizing i with
  | nil => simp [hankelOuter]
  | cons qi rest ih =>
    simp only [hankelOuter, hankelInner_add, ih (i + 1)]
    grind

theorem hankelInner_zero (qs : List Int) (qi : Int) (i j : Nat) :
    hankelInner (fun _ => 0) qs qi i j = 0 := by
  induction qs generalizing j with
  | nil => simp [hankelInner]
  | cons qj rest ih => simp [hankelInner, ih (j + 1)]

theorem hankelOuter_zero (xs qs : List Int) (i : Nat) :
    hankelOuter (fun _ => 0) xs qs i = 0 := by
  induction xs generalizing i with
  | nil => simp [hankelOuter]
  | cons qi rest ih => simp [hankelOuter, hankelInner_zero, ih (i + 1)]

theorem hankelInner_scale (c : Int) (m : Nat → Int) (qs : List Int) (qi : Int) (i j : Nat) :
    hankelInner (fun k => c * m k) qs qi i j = c * hankelInner m qs qi i j := by
  induction qs generalizing j with
  | nil => simp [hankelInner]
  | cons qj rest ih =>
    simp only [hankelInner, ih (j + 1)]
    grind

theorem hankelOuter_scale (c : Int) (m : Nat → Int) (xs qs : List Int) (i : Nat) :
    hankelOuter (fun k => c * m k) xs qs i = c * hankelOuter m xs qs i := by
  induction xs generalizing i with
  | nil => simp [hankelOuter]
  | cons qi rest ih =>
    simp only [hankelOuter, hankelInner_scale, ih (i + 1)]
    grind

/-- Spectral sum ∑_{(v,w)} w * v^d * q(v)^2. -/
def spectralQuadSum (atoms : List (Int × Int)) (d : Nat) (qs : List Int) : Int :=
  match atoms with
  | [] => 0
  | (v, w) :: rest => w * v ^ d * (polyEval qs v * polyEval qs v) + spectralQuadSum rest d qs

/-- Theorem 6.1 (Identity (39)):
    q^T S_N q = ∑_a w_a v_a q(v_a)^2 and q^T H_N q = ∑_a w_a q(v_a)^2. -/
theorem hankel_spectral_identity (atoms : List (Int × Int)) (d : Nat) (qs : List Int) :
    quadForm (fun k => moment atoms (k + d)) qs = spectralQuadSum atoms d qs := by
  induction atoms with
  | nil =>
    unfold quadForm spectralQuadSum
    exact hankelOuter_zero qs qs 0
  | cons head rest ih =>
    cases head with
    | mk v w =>
      unfold quadForm at ih ⊢
      simp only [moment, spectralQuadSum]
      rw [hankelOuter_add, ← ih]
      have hs := singleAtomQuad_eq v w d qs
      unfold singleAtomQuad quadForm at hs
      rw [hs]

/-- Upper Hausdorff localizer quadratic form q^T U_N^θ q = θ (q^T H_N q) - (q^T S_N q). -/
def upperLocalizerQuad (atoms : List (Int × Int)) (θ : Int) (qs : List Int) : Int :=
  θ * quadForm (fun k => moment atoms k) qs - quadForm (fun k => moment atoms (k + 1)) qs

def upperSpectralSum (atoms : List (Int × Int)) (θ : Int) (qs : List Int) : Int :=
  match atoms with
  | [] => 0
  | (v, w) :: rest => w * (θ - v) * (polyEval qs v * polyEval qs v) + upperSpectralSum rest θ qs

/-- Theorem 6.1 (Identity (40)):
    q^T U_N^θ q = ∑_a w_a (θ - v_a) q(v_a)^2. -/
theorem upper_localizer_identity (atoms : List (Int × Int)) (θ : Int) (qs : List Int) :
    upperLocalizerQuad atoms θ qs = upperSpectralSum atoms θ qs := by
  unfold upperLocalizerQuad
  have h0 : quadForm (fun k => moment atoms k) qs = spectralQuadSum atoms 0 qs := by
    have h := hankel_spectral_identity atoms 0 qs
    simpa [Nat.add_zero] using h
  have h1 := hankel_spectral_identity atoms 1 qs
  rw [h0, h1]
  clear h0 h1
  induction atoms with
  | nil => simp [spectralQuadSum, upperSpectralSum]
  | cons head rest ih =>
    cases head with
    | mk v w =>
      simp only [spectralQuadSum, upperSpectralSum, Int.pow_zero, Int.pow_one]
      grind

/-- Theorem 6.1 (Sufficiency): If every visible atom satisfies w_a ≥ 0 and 0 ≤ v_a ≤ θ,
    then BOTH S_N ⪰ 0 and U_N^θ ⪰ 0 (for every polynomial q). -/
theorem hausdorff_sufficiency (atoms : List (Int × Int)) (θ : Int) (qs : List Int)
    (hAtoms : ∀ p ∈ atoms, 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ θ) :
    0 ≤ quadForm (fun k => moment atoms (k + 1)) qs ∧
    0 ≤ upperLocalizerQuad atoms θ qs := by
  rw [hankel_spectral_identity, upper_localizer_identity]
  induction atoms with
  | nil => simp [spectralQuadSum, upperSpectralSum]
  | cons head rest ih =>
    cases head with
    | mk v w =>
      have hhead := hAtoms (v, w) (List.Mem.head rest)
      have hrest := ih (fun p hp => hAtoms p (List.Mem.tail (v, w) hp))
      have hsq : 0 ≤ polyEval qs v * polyEval qs v := sq_nonneg (polyEval qs v)
      have hS : 0 ≤ w * v ^ 1 * (polyEval qs v * polyEval qs v) := by
        rw [Int.pow_one]
        exact Int.mul_nonneg (Int.mul_nonneg hhead.1 hhead.2.1) hsq
      have hU : 0 ≤ w * (θ - v) * (polyEval qs v * polyEval qs v) := by
        have hdiff : 0 ≤ θ - v := by omega
        exact Int.mul_nonneg (Int.mul_nonneg hhead.1 hdiff) hsq
      simp only [spectralQuadSum, upperSpectralSum]
      exact ⟨Int.add_nonneg hS hrest.1, Int.add_nonneg hU hrest.2⟩

/-- Theorem 6.1 (Necessity via Lagrange polynomial isolation):
    If a polynomial qs vanishes at every atom except a single offending atom (v0, w0)
    with w0 > 0, v0 > θ, and polyEval qs v0 ≠ 0, then q^T U^θ q < 0 strictly! -/
theorem hausdorff_necessity_witness (rest : List (Int × Int)) (v0 w0 θ : Int) (qs : List Int)
    (hw0 : 0 < w0) (hv0 : θ < v0) (hq0 : polyEval qs v0 ≠ 0)
    (hvanish : ∀ p ∈ rest, polyEval qs p.1 = 0) :
    upperLocalizerQuad ((v0, w0) :: rest) θ qs < 0 := by
  rw [upper_localizer_identity]
  have hrest0 : upperSpectralSum rest θ qs = 0 := by
    induction rest with
    | nil => rfl
    | cons h t ih =>
      cases h with
      | mk v w =>
        have hv := hvanish (v, w) (List.Mem.head t)
        have ht := ih (fun p hp => hvanish p (List.Mem.tail (v, w) hp))
        simp [upperSpectralSum, hv, ht]
  simp only [upperSpectralSum, hrest0, Int.add_zero]
  have hsqpos : 0 < polyEval qs v0 * polyEval qs v0 := by
    by_cases hpos : 0 < polyEval qs v0
    · exact Int.mul_pos hpos hpos
    · have hneg : polyEval qs v0 < 0 := by omega
      have hneg' : 0 < -polyEval qs v0 := by omega
      have hm := Int.mul_pos hneg' hneg'
      have heq : (-polyEval qs v0) * (-polyEval qs v0) = polyEval qs v0 * polyEval qs v0 := by grind
      omega
  have hdiff : 0 < v0 - θ := by omega
  have hpos : 0 < w0 * (v0 - θ) * (polyEval qs v0 * polyEval qs v0) :=
    Int.mul_pos (Int.mul_pos hw0 hdiff) hsqpos
  have heq : w0 * (θ - v0) * (polyEval qs v0 * polyEval qs v0)
             = -(w0 * (v0 - θ) * (polyEval qs v0 * polyEval qs v0)) := by grind
  omega

/-! ## Section 2: Exact Four-Kick Rational Frame & Localizer Certificates (Section 7) -/

/-- Four balanced Bloch vectors v_1=(1,0,0), v_2=(0,1,0), v_3=(0,0,1), v_4=(-1,-1,-1).
    Pairwise commutators C_{jk} = i[v_j·σ, v_k·σ] = -2 (v_j × v_k)·σ.
    On Bloch vector e_a, ad_{c·σ}^2(e_a·σ) = 4 (|c|^2 e_a - (c·e_a) c)·σ.
    Hence 24 G_{ab} = ∑_{j<k} 4 (|2(v_j×v_k)|^2 δ_{ab} - (2(v_j×v_k))_a (2(v_j×v_k))_b)
                    = 16 ∑_{j<k} (|v_j×v_k|^2 δ_{ab} - (v_j×v_k)_a (v_j×v_k)_b).
    So 3 G_{ab} = 2 ∑_{j<k} (|v_j×v_k|^2 δ_{ab} - (v_j×v_k)_a (v_j×v_k)_b). -/
def v4List : List (Int × Int × Int) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]

def cross3 (u v : Int × Int × Int) : Int × Int × Int :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1   - u.1   * v.2.2,
   u.1   * v.2.1 - u.2.1 * v.1)

def comp3 (u : Int × Int × Int) : Nat → Int
  | 0 => u.1
  | 1 => u.2.1
  | _ => u.2.2

def normSq3 (u : Int × Int × Int) : Int :=
  u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2

def pairs4 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Exact entry (3 * G)_{a,b} computed directly from the 6 pairwise cross products. -/
def threeG (a b : Nat) : Int :=
  2 * pairs4.foldl (fun acc p =>
    let u := v4List.getD p.1 (0, 0, 0)
    let v := v4List.getD p.2 (0, 0, 0)
    let w := cross3 u v
    let delta : Int := if a == b then normSq3 w else 0
    acc + (delta - comp3 w a * comp3 w b)) 0

/-- Equation (45): Exact Bloch frame matrix 3 G = [[12, 2, 2], [2, 12, 2], [2, 2, 12]],
    i.e. G = [[4, 2/3, 2/3], [2/3, 4, 2/3], [2/3, 2/3, 4]]. -/
theorem four_kick_frame_matrix_exact :
    threeG 0 0 = 12 ∧ threeG 0 1 = 2 ∧ threeG 0 2 = 2 ∧
    threeG 1 0 = 2  ∧ threeG 1 1 = 12 ∧ threeG 1 2 = 2 ∧
    threeG 2 0 = 2  ∧ threeG 2 1 = 2  ∧ threeG 2 2 = 12 := by
  decide

/-- Equation (45) spectrum: 3G has exact eigenvectors (1,-1,0) and (1,0,-1) with eigenvalue 10
    (so G has eigenvalue 10/3 with multiplicity 2) and (1,1,1) with eigenvalue 16 (G eigenvalue 16/3). -/
theorem four_kick_spectrum_exact :
    -- (3G)(1,-1,0) = 10*(1,-1,0)
    (threeG 0 0 - threeG 0 1 = 10 ∧ threeG 1 0 - threeG 1 1 = -10 ∧ threeG 2 0 - threeG 2 1 = 0) ∧
    -- (3G)(1,0,-1) = 10*(1,0,-1)
    (threeG 0 0 - threeG 0 2 = 10 ∧ threeG 1 0 - threeG 1 2 = 0 ∧ threeG 2 0 - threeG 2 2 = -10) ∧
    -- (3G)(1,1,1) = 16*(1,1,1)
    (threeG 0 0 + threeG 0 1 + threeG 0 2 = 16 ∧
     threeG 1 0 + threeG 1 1 + threeG 1 2 = 16 ∧
     threeG 2 0 + threeG 2 1 + threeG 2 2 = 16) := by
  decide

/-- Equation (46): Exact resolvent moments b_n = x_0^n Tr((G + x_0 I)^{-(n+1)}) at x_0 = 2.
    Since spec(G + 2I) = {16/3, 16/3, 22/3},
      b_n = 2^n * (2 * (3/16)^(n+1) + (3/22)^(n+1))
          = 3^(n+1) * (2 / 8^(n+1) / 2 + ...): explicitly
      b_n = 2 * (3/16) * (3/8)^n + (3/22) * (3/11)^n.
    Check all five moments (45/88, 1377/7744, 42849/681472, 1351809/59969536, 43116705/5277319168)
    by exact cleared-denominator integer identities! -/
theorem four_kick_resolvent_moments_exact :
    -- b_0 = 3/8 + 3/22 = 45/88
    (3 * 22 + 3 * 8) * 88 = 45 * (8 * 22) ∧
    -- b_1 = 9/64 + 9/242 = 1377/7744
    (9 * 242 + 9 * 64) * 7744 = 1377 * (64 * 242) ∧
    -- b_2 = 27/512 + 27/2662 = 42849/681472
    (27 * 2662 + 27 * 512) * 681472 = 42849 * (512 * 2662) ∧
    -- b_3 = 81/4096 + 81/29282 = 1351809/59969536
    (81 * 29282 + 81 * 4096) * 59969536 = 1351809 * (4096 * 29282) ∧
    -- b_4 = 243/32768 + 243/322102 = 43116705/5277319168
    (243 * 322102 + 243 * 32768) * 5277319168 = 43116705 * (32768 * 322102) := by
  decide

/-- Equation (47): Exact localizer U_1^{3/8} for the true gap c = 10/3 (θ = 2/(10/3 + 2) = 3/8).
    Entries: u00 = (3/8) b_0 - b_1 = 27/1936,
             u01 = (3/8) b_1 - b_2 = 81/21296,
             u11 = (3/8) b_2 - b_3 = 243/234256.
    Moreover, det(U_1^{3/8}) = 0 and for EVERY rational vector q = (q0/d, q1/d),
    234256 * q^T U_1^{3/8} q = 27 * (11 q0 + 3 q1)^2 ≥ 0! -/
theorem four_kick_localizer_true_entries :
    -- (3/8)*(45/88) - 1377/7744 = 27/1936
    (3 * 45 * 7744 - 1377 * 8 * 88) * 1936 = 27 * (8 * 88 * 7744) ∧
    -- (3/8)*(1377/7744) - 42849/681472 = 81/21296
    (3 * 1377 * 681472 - 42849 * 8 * 7744) * 21296 = 81 * (8 * 7744 * 681472) ∧
    -- (3/8)*(42849/681472) - 1351809/59969536 = 243/234256
    (3 * 42849 * 59969536 - 1351809 * 8 * 681472) * 234256 = 243 * (8 * 681472 * 59969536) ∧
    -- det(U_1^{3/8}) = u00*u11 - u01^2 = 0
    (27 * 243) * (21296 * 21296) = (81 * 81) * (1936 * 234256) := by
  decide

/-- Positive semidefiniteness of U_1^{3/8} on ALL integer (hence all rational) vectors (q0, q1):
    With common denominator 234256 = 121 * 1936 = 11 * 21296,
      234256 * U_1^{3/8} = [[3267, 891], [891, 243]] = 27 * [[121, 33], [33, 9]],
    so q^T (234256 U_1^{3/8}) q = 27 * (11 q0 + 3 q1)^2 ≥ 0 for all q0, q1! -/
theorem four_kick_true_gap_psd (q0 q1 : Int) :
    3267 * q0 * q0 + 2 * 891 * q0 * q1 + 243 * q1 * q1 = 27 * (11 * q0 + 3 * q1) ^ 2 ∧
    0 ≤ 3267 * q0 * q0 + 2 * 891 * q0 * q1 + 243 * q1 * q1 := by
  have heq : 3267 * q0 * q0 + 2 * 891 * q0 * q1 + 243 * q1 * q1 = 27 * (11 * q0 + 3 * q1) ^ 2 := by
    grind
  refine ⟨heq, ?_⟩
  rw [heq, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact Int.mul_nonneg (by omega) (sq_nonneg (11 * q0 + 3 * q1))

/-- Equation (48): Exact refutation of the false gap claim c = 4 (θ = 2/(4+2) = 1/3).
    Entries of U_1^{1/3}:
      u00 = (1/3) b_0 - b_1 = -57/7744,
      u01 = (1/3) b_1 - b_2 = -2457/681472,
      u11 = (1/3) b_2 - b_3 = -94905/59969536.
    For the rational witness q = (-8/3, 88/9) = (-24/9, 88/9),
      q^T U_1^{1/3} q = -1/64 < 0! -/
theorem four_kick_false_gap_refuted :
    -- Entry checks for U_1^{1/3}
    (45 * 7744 - 3 * 1377 * 88) * 7744 = (-57) * (3 * 88 * 7744) ∧
    (1377 * 681472 - 3 * 42849 * 7744) * 681472 = (-2457) * (3 * 7744 * 681472) ∧
    (42849 * 59969536 - 3 * 1351809 * 681472) * 59969536 = (-94905) * (3 * 681472 * 59969536) ∧
    -- Exact witness evaluation: with common denominator 59969536 = 7744*7744 = 88*681472
    -- and q = (-24/9, 88/9), 59969536 * 81 * (q^T U_1^{1/3} q) = 59969536 * 81 * (-1/64)
    ((-57 * 7744) * (-24) * (-24) + 2 * (-2457 * 88) * (-24) * 88 + (-94905) * 88 * 88) * 64
      = (-1) * (59969536 * 81) := by
  decide

/-! ## Section 3: Nonnormal Jordan-Block Counterexample (Limitation 6) -/

/-- Upper-triangular 2x2 matrix [[a, b], [0, a]] with equal diagonal entries. -/
structure Upper2 where
  diag : Int
  off  : Int
deriving DecidableEq

def upperMul (X Y : Upper2) : Upper2 :=
  ⟨X.diag * Y.diag, X.diag * Y.off + X.off * Y.diag⟩

def upperPow (X : Upper2) : Nat → Upper2
  | 0 => ⟨1, 0⟩
  | n + 1 => upperMul X (upperPow X n)

def upperTrace (X : Upper2) : Int := 2 * X.diag

/-- Limitation 6: For ANY shear M and shift a = (1 + x_0)^{-1} (cleared denominator),
    every power of the upper-triangular resolvent [[a, b], [0, a]] has the exact same
    diagonal (and trace 2 a^n) as [[a, 0], [0, a]], completely blind to M! -/
theorem nonnormal_resolvent_trace_blind (a b : Int) (n : Nat) :
    (upperPow ⟨a, b⟩ n).diag = a ^ n ∧
    upperTrace (upperPow ⟨a, b⟩ n) = upperTrace (upperPow ⟨a, 0⟩ n) := by
  have hdiag : ∀ x y : Int, (upperPow ⟨x, y⟩ n).diag = x ^ n := by
    intro x y
    induction n with
    | zero => simp [upperPow]
    | succ k ih =>
      simp only [upperPow, upperMul, ih, Int.pow_succ, Int.mul_comm]
  refine ⟨hdiag a b, ?_⟩
  unfold upperTrace
  rw [hdiag a b, hdiag a 0]

end HausdorffCertificates
