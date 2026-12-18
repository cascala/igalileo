# Writes the case lemmas of cafe/lean/project/TwoThirdsP7.lean (bz7_loc_*, bz7_win_*, bz7_opt_*,
# bz7_22, bz7_55, bz7_25) to classes.lean in the current folder: python3 two_thirds_p7_gen.py
# For each class (q⁻¹, r⁻¹) mod 7 where Bzdęga's bound gives 5, it lists the values of (F, X, Y)
# and the range of g = ⌊n/(qr)⌋ for which a term of Bloom's formula is extreme, and writes the
# Lean statements and proof scripts around that table.
import itertools
p=7
def options(qi,ri,a,sg):
    out=[]
    a1=(a-ri)%p
    for F0,X,Y in itertools.product(range(3),(0,1),(0,1)):
        F1=F0+(a<ri)+X-1; F2=F0+(a<qi)+Y-1; F3=F1+(a1<qi)+Y-1
        if min(F1,F2,F3)<0 or max(F1,F2,F3)>2: continue
        e=(F0==0)-(F1==0)-(F2==0)+(F3==0)
        if sg*e==1:
            a2=(a-qi)%p; a3=(a1-qi)%p
            gs=[g for g in range(p) if all(not(F==0 and aa>g) and not(F==2 and aa<=g) for F,aa in zip((F0,F1,F2,F3),(a,a1,a2,a3)))]
            if gs:
                assert gs==list(range(gs[0],gs[-1]+1))
                out.append((a,F0,X,Y,gs[0],gs[-1]))
        assert abs(e)<=1 or not True, (qi,ri,a,F0,X,Y,e)
    return out
def gen(name,qi,ri,sg):
    byA={a:options(qi,ri,a,sg) for a in range(p)}
    assert max(len(v) for v in byA.values())<=4
    w=(qi*ri)%p; t=(qi*ri)//p
    S = '' if sg==1 else '-'
    PAD=lambda F,X,Y: f"({F} = 0 ∧ {X} = 0 ∧ {Y} = 0 ∧ (1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0)"
    def D(j,F,X,Y,g,e):
        ds=[f"{S}{e} ≤ 0"]+[f"({F} = {o[1]} ∧ {X} = {o[2]} ∧ {Y} = {o[3]} ∧ {o[4]} ≤ {g} ∧ {g} ≤ {o[5]})" for o in byA[j]]
        ds+= [PAD(F,X,Y)]*(5-len(ds))
        return " ∨ ".join(ds)
    def optconj(a,F,X,Y,g,e):
        return " ∧\n      ".join(f"({a} = {j} → {S}{e} ≤ 1 ∧ ({D(j,F,X,Y,g,e)}))" for j in range(p))
    optdisj=optconj
    L=[]
    L.append(f"""
set_option maxHeartbeats 4000000 in
theorem bz7_loc_{name} (qi ri g a0 a1 a2 a3 : ℕ) (F0 F1 F2 F3 X Y e : ℤ) (hqi : qi = {qi}) (hri : ri = {ri})
    (ha0 : a0 < 7) (hg : g < 7)
    (hX : X = 0 ∨ X = 1) (hY : Y = 0 ∨ Y = 1)
    (ha1 : a1 = if a0 < ri then a0 + 7 - ri else a0 - ri)
    (ha2 : a2 = if a0 < qi then a0 + 7 - qi else a0 - qi)
    (ha3 : a3 = if a1 < qi then a1 + 7 - qi else a1 - qi)
    (hF1 : F1 = F0 + ((if a0 < ri then 1 else 0) + X - 1))
    (hF2 : F2 = F0 + ((if a0 < qi then 1 else 0) + Y - 1))
    (hF3 : F3 = F1 + ((if a1 < qi then 1 else 0) + Y - 1))
    (r0 : 0 ≤ F0 ∧ F0 ≤ 2) (r1 : 0 ≤ F1 ∧ F1 ≤ 2) (r2 : 0 ≤ F2 ∧ F2 ≤ 2) (r3 : 0 ≤ F3 ∧ F3 ≤ 2)
    (z0 : F0 ≠ 0 ∨ a0 ≤ g) (z1 : F1 ≠ 0 ∨ a1 ≤ g) (z2 : F2 ≠ 0 ∨ a2 ≤ g) (z3 : F3 ≠ 0 ∨ a3 ≤ g)
    (w0 : F0 ≠ 2 ∨ g < a0) (w1 : F1 ≠ 2 ∨ g < a1) (w2 : F2 ≠ 2 ∨ g < a2) (w3 : F3 ≠ 2 ∨ g < a3)
    (he : e = (if F0 = 0 then 1 else 0) - (if F1 = 0 then 1 else 0) - (if F2 = 0 then 1 else 0) +
      (if F3 = 0 then 1 else 0)) :
    {optconj('(a0 : ℤ)','F0','X','Y','(g : ℤ)','e')} := by
  subst hqi hri
  have hF0 : F0 = 0 ∨ F0 = 1 ∨ F0 = 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h
     norm_cast at h
     subst h
     norm_num at ha1
     subst ha1
     norm_num at ha2
     subst ha2
     norm_num at ha3
     subst ha3
     norm_num at hF1 hF2 hF3
     subst hF1 hF2 hF3
     rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases hF0 with rfl | rfl | rfl <;>
       (norm_num at he
        subst he
        (try norm_num) <;> omega))
""")
    V=lambda x: " ".join(f"{x}{i}" for i in range(7))
    hyps=[]
    for i in range(6): hyps.append(f"(hs{i+1} : a{i+1} = if a{i} < {w} then a{i} + (7 - {w}) else a{i} - {w})")
    for i in range(7): hyps.append(f"(hp{i} : BzPos {7-qi} {7-ri} {ri} q a{i} F{i} X{i} Y{i} b{i} n{i})")
    for i in range(6): hyps.append(f"(hl{i+1} : BzLink q s b{i} b{i+1} n{i} n{i+1})")
    for i in range(7): hyps.append(f"(ho{i} : {optconj(f'a{i}',f'F{i}',f'X{i}',f'Y{i}','g',f'e{i}')})")
    script=["  interval_cases a0"]
    for i in range(1,7): script.append(f"  all_goals (norm_num at hs{i}; subst hs{i})")
    projs=["1","2.1","2.2.1","2.2.2.1","2.2.2.2.1","2.2.2.2.2.1","2.2.2.2.2.2"]
    for i in range(7):
        script.append(f"  all_goals first\n"+"\n".join(f"    | (obtain ⟨hb{i}, h{i}⟩ := ho{i}.{pr} rfl)" for pr in projs))
        script.append(f"  all_goals clear ho{i}")
    for i in range(7):
        script.append(f"""  all_goals (try (
    have hw{i} : {S}e{i} ≤ 0 := by
      rcases h{i} with hz | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩ | ⟨_, _, _, hg1, _⟩
      · exact hz
      all_goals exact absurd hg1 (by decide)
    clear h{i} hp{i}))""")
    for i in range(7):
        script.append(f"""  all_goals (try (rcases h{i} with hz{i} | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ | ⟨rfl, rfl, rfl, hg1, hg2⟩ <;>
    first
    | (exact absurd hg1 (by decide))
    | (have := hz{i}; omega)
    | skip))""")
    script.append("  all_goals try omega")
    script.append("  all_goals (unfold BzPos BzLink at *; norm_num at *)")
    for i in range(1,7): script.append(f"  all_goals (obtain ⟨hl{i}a | hl{i}a, hl{i}b⟩ := hl{i})")
    script.append("  all_goals omega")
    L.append(f"""
set_option linter.unreachableTactic false in\nset_option maxHeartbeats 40000000 in
theorem bz7_win_{name} {{q s g {V('a')} {V('F')} {V('X')} {V('Y')} {V('b')} {V('n')} {V('e')} : ℤ}}
    (hq : 11 ≤ q) (hs0 : 0 ≤ s) (hsq : s < q) (ha0 : 0 ≤ a0) (ha0' : a0 < 7)
    """+"\n    ".join(hyps)+f"""
    (hn : n0 ≤ n6 + 1) :
    {S}({' + '.join(f'e{i}' for i in range(7))}) ≤ 4 := by
"""+"\n".join(script)+"\n")
    # concrete
    def K(i): return f"((n : ℤ) - ({i} : ℕ))"
    optl=[]
    L.append(f"""
theorem bz7_opt_{name} (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (hqi : bzi 7 q = {qi}) (hri : bzi 7 r = {ri})
    (n i : ℕ) (hn : n < 7 * q * r) (hi : i < 7) :
    {optdisj('(bzr 7 q r ((n : ℤ) - i) : ℤ)','bzF 7 q r ((n : ℤ) - i)','(if bzr r 7 q ((n : ℤ) - i) < bzi r 7 then 1 else 0 : ℤ)','(if bzr q r 7 ((n : ℤ) - i) < bzi q 7 then 1 else 0 : ℤ)','((n / (q * r) : ℕ) : ℤ)','bzE 7 q r n i')} := by
  have npq := prime_ndvd 7 q h7q
  have npr := prime_ndvd 7 r h7r
  set k : ℤ := (n : ℤ) - i with hk
  have hb : bzr q r 7 (k - q) = bzr q r 7 k := by
    have := bzr_shift_mul q r 7 k 1
    rwa [mul_one] at this
  have hF3 := bzF_sub_r 7 q r h7q hqr h7r (k - q)
  rw [hb] at hF3
  obtain ⟨s1, s2⟩ := bz_sums 7 q r
  have hP : (n : ℤ) < ((7 : ℕ) : ℤ) * q * r := by exact_mod_cast hn
  have hip7 : (i : ℤ) + 1 ≤ ((7 : ℕ) : ℤ) := by exact_mod_cast hi
  have hip : (i : ℤ) + 1 ≤ 7 := by exact_mod_cast hi
  have hqr0 : 0 < q * r := Nat.mul_pos hq.out.pos hr.out.pos
  have hg : n / (q * r) < 7 := Nat.div_lt_of_lt_mul (by rw [show q * r * 7 = 7 * q * r by ring]; exact hn)
  have q0 : (0 : ℤ) ≤ q := by positivity
  have r0 : (0 : ℤ) ≤ r := by positivity
  have i0 : (0 : ℤ) ≤ i := by positivity
  exact bz7_loc_{name} (bzi 7 q) (bzi 7 r) (n / (q * r)) (bzr 7 q r k) (bzr 7 q r (k - q))
    (bzr 7 q r (k - r)) (bzr 7 q r (k - q - r)) (bzF 7 q r k) (bzF 7 q r (k - q))
    (bzF 7 q r (k - r)) (bzF 7 q r (k - q - r))
    (if bzr r 7 q k < bzi r 7 then 1 else 0) (if bzr q r 7 k < bzi q 7 then 1 else 0)
    (bzE 7 q r n i) hqi hri (bzr_lt 7 q r k) hg
    (by split_ifs <;> simp) (by split_ifs <;> simp)
    (bzr_sub_q 7 q r npq npr k) (bzr_sub_r 7 q r npq npr k) (bzr_sub_r 7 q r npq npr (k - q))
    (by rw [bzF_sub_q 7 q r h7q hqr h7r k])
    (by rw [bzF_sub_r 7 q r h7q hqr h7r k])
    (by rw [hF3])
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bzF_range 7 q r h7q hqr h7r _ (by omega) (by omega))
    (bz_z 7 q r h7q hqr h7r _ n (by omega)) (bz_z 7 q r h7q hqr h7r _ n (by omega))
    (bz_z 7 q r h7q hqr h7r _ n (by omega)) (bz_z 7 q r h7q hqr h7r _ n (by omega))
    (bz_w 7 q r h7q hqr h7r _ n (by omega)) (bz_w 7 q r h7q hqr h7r _ n (by omega))
    (bz_w 7 q r h7q hqr h7r _ n (by omega)) (bz_w 7 q r h7q hqr h7r _ n (by omega))
    (by unfold bzE
        rw [← hk]
        rw [bzs_F 7 q r h7q hqr h7r, bzs_F 7 q r h7q hqr h7r, bzs_F 7 q r h7q hqr h7r,
          bzs_F 7 q r h7q hqr h7r])
""")
    args=["(by exact_mod_cast hq11)","(by positivity)","(by exact_mod_cast bzr_lt q r 7 1)","(by positivity)","(by exact_mod_cast bzr_lt 7 q r _)"]
    for i in range(6): args.append(f"(bz7_astep q r h7q h7r {w} (by norm_num) hw {w} (by norm_num) n {i} {i+1} rfl)")
    for i in range(7): args.append(f"(bz7_pos q r h7q hqr h7r {7-qi} {7-ri} {ri} (by rw [hqi]; norm_num) (by rw [hri]; norm_num) (by rw [hri]; norm_num) {K(i)})")
    for i in range(6): args.append(f"(bz7_link q r h7q hqr n {i} {i+1} rfl)")
    for i in range(7): args.append(f"(bz7_opt_{name} q r h7q hqr h7r hqi hri n {i} hn (by norm_num))")
    args.append("(bz7_eta r hr11 n)")
    L.append(f"""
set_option maxHeartbeats 4000000 in
theorem bz7_{name} (q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime] [h7 : Fact (Nat.Prime 7)]
    (h7q : 7 ≠ q) (hqr : q ≠ r) (h7r : 7 ≠ r) (hqi : bzi 7 q = {qi}) (hri : bzi 7 r = {ri})
    (hq11 : 11 ≤ q) (hr11 : 11 ≤ r) (n : ℕ) (hn : n < 7 * q * r) :
    {S}(cyclotomic (7 * q * r) ℤ).coeff n ≤ 4 := by
  have sq := bzi_spec 7 q (prime_ndvd 7 q h7q)
  have sr := bzi_spec 7 r (prime_ndvd 7 r h7r)
  rw [hqi] at sq
  rw [hri] at sr
  have h7z : (7 : ZMod 7) = 0 := by exact_mod_cast ZMod.natCast_self 7
  have hw : (({w} : ℕ) : ZMod 7) * ((q * r : ℕ) : ZMod 7) = 1 := by
    push_cast at sq sr ⊢
    linear_combination ({ri} * (r : ZMod 7)) * sq + sr - ({t} * (q : ZMod 7) * r) * h7z
  rw [bloomE 7 q r h7q hqr h7r n hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact bz7_win_{name}
    """+"\n    ".join(args)+"\n")
    return "".join(L)
out=gen('22',2,2,1)+gen('55',5,5,1)+gen('25',2,5,-1)
open('classes.lean','w').write(out)
print(len(out.splitlines()))
# check the decide key
def U(p,M,m,g,a): return (M+m<=p+a and a<m)+(a+p<M+m and a<=g and g+M+m<a+2*p)+(M+m<=a and a<=g+M+m and g<a)
def Lw(p,M,m,g,a): return (M<=a<M+m)+(m<=a and a<M and a<=g+m and g+M<a+p)
ok=True
for a,b,g in itertools.product(range(7),repeat=3):
    M=max(a,b);m=min(a,b)
    su=sum(U(7,M,m,g,x) for x in range(7)); sl=sum(Lw(7,M,m,g,x) for x in range(7))
    if not (su<=4 or (a,b) in [(2,2),(5,5)]): ok=False; print('U',a,b,g,su)
    if not (sl<=4 or (a,b) in [(2,5),(5,2)]): ok=False; print('L',a,b,g,sl)
print('key ok',ok)
