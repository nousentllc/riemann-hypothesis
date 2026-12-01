import FamilyRows
import Chunk0Lift05
namespace FM06.LowerSum0_111
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 111 entries 0 28 = (23915226077825679341347/9605162112000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 111 entries 28 28 = (14513160640719630969353/31190018333286400000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 111 entries 0 56 = (4172625334273204614281061654611/1411986750268969056000000000000 : Rat) := by
  rw [terms_split 111 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 111 entries 56 28 = (145815874863618342125331509/873247304368658880000000000 : Rat) := by
  decide +kernel
theorem s_84_28 : terms 111 entries 84 28 = (5090086648844894741079881/198427700738913280000000000 : Rat) := by
  decide +kernel
theorem s_56_56 : terms 111 entries 56 56 = (563831304485263384580512183061577691259/2926967141593360871033446996992000000000 : Rat) := by
  rw [terms_split 111 entries 56 28 28, s_56_28, s_84_28]
  decide +kernel
theorem s_0_112 : terms 111 entries 0 112 = (457814596667994941885181264065850374458178979283640672207/145440555405492082871800062497508369904524672000000000000 : Rat) := by
  rw [terms_split 111 entries 0 56 56, s_0_56, s_56_56]
  decide +kernel
theorem cesaro : cesLo 111 = (457814596667994941885181264065850374458178979283640672207/145440555405492082871800062497508369904524672000000000000 : Rat) := by
  rw [ces_terms_cap 111 700 (by decide), primes_eq, entries_eq]
  exact s_0_112
end FM06.LowerSum0_111
namespace FM06.Lower.C0.N111
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨111, (11047433/1048576 : Rat), (5523717/524288 : Rat), (48222249333471/10240000000000 : Rat), (376790475313/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (457814596667994941885181264065850374458178979283640672207/145440555405492082871800062497508369904524672000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1197520059079/160000000000 : Rat)
theorem core_eq : coreData 111 = base := by
  unfold coreData; simp only [show 111<NP by decide,ite_true,FM06.LowerSum0_111.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((364097094555+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,226856054548), (3,144069167231), (5,91368642184), (7,77236556840), (11,61406099874), (13,56367808712), (17,49088673370), (19,46342333333), (23,41966069491), (29,37187712966), (31,35912067025), (37,32728828473), (41,31006266114), (43,30237436465), (47,28849278875), (53,27067213687), (59,25565522068), (61,25112793422), (67,23883762215), (71,23150427230), (73,22806888968), (79,21854210827), (83,21277252803), (89,20485628719), (97,19545638020), (101,19116713501), (103,18914364686), (107,18520163764), (109,18332913161)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1720 1780 364097094555 weights = [1722, 1728, 1734, 1740, 1746, 1750, 1752, 1758, 1760, 1764, 1770, 1776] := by decide +kernel
theorem family (q : Nat) (lo : 1720≤q) (hi : q<1780) :
    sumDiv q (wList anchor) 0 ≤ 364097094555 ∨ Ankeny.Checker.checkGen q 111=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=364097094555) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1722.fallback
    · exact Q1728.fallback
    · exact Q1734.fallback
    · exact Q1740.fallback
    · exact Q1746.fallback
    · exact Q1750.fallback
    · exact Q1752.fallback
    · exact Q1758.fallback
    · exact Q1760.fallback
    · exact Q1764.fallback
    · exact Q1770.fallback
    · exact Q1776.fallback
def rowData : List FM06.LowerRows.Row := [⟨1720,1721,11006,11007⟩, ⟨1721,1722,11007,11007⟩, ⟨1722,1723,11007,11008⟩, ⟨1723,1724,11008,11009⟩, ⟨1724,1725,11009,11010⟩, ⟨1725,1726,11010,11011⟩, ⟨1726,1727,11011,11012⟩, ⟨1727,1728,11012,11013⟩, ⟨1728,1729,11013,11013⟩, ⟨1729,1730,11013,11014⟩, ⟨1730,1731,11014,11015⟩, ⟨1731,1732,11015,11016⟩, ⟨1732,1733,11016,11017⟩, ⟨1733,1734,11017,11018⟩, ⟨1734,1735,11018,11018⟩, ⟨1735,1736,11018,11019⟩, ⟨1736,1737,11019,11020⟩, ⟨1737,1738,11020,11021⟩, ⟨1738,1739,11021,11022⟩, ⟨1739,1740,11022,11023⟩, ⟨1740,1741,11023,11024⟩, ⟨1741,1742,11024,11024⟩, ⟨1742,1743,11024,11025⟩, ⟨1743,1744,11025,11026⟩, ⟨1744,1745,11026,11027⟩, ⟨1745,1746,11027,11028⟩, ⟨1746,1747,11028,11029⟩, ⟨1747,1748,11029,11030⟩, ⟨1748,1749,11030,11030⟩, ⟨1749,1750,11030,11031⟩, ⟨1750,1751,11031,11032⟩, ⟨1751,1752,11032,11033⟩, ⟨1752,1753,11033,11034⟩, ⟨1753,1754,11034,11035⟩, ⟨1754,1755,11035,11035⟩, ⟨1755,1756,11035,11036⟩, ⟨1756,1757,11036,11037⟩, ⟨1757,1758,11037,11038⟩, ⟨1758,1759,11038,11039⟩, ⟨1759,1760,11039,11040⟩, ⟨1760,1761,11040,11040⟩, ⟨1761,1762,11040,11041⟩, ⟨1762,1763,11041,11042⟩, ⟨1763,1764,11042,11043⟩, ⟨1764,1765,11043,11044⟩, ⟨1765,1766,11044,11045⟩, ⟨1766,1767,11045,11045⟩, ⟨1767,1768,11045,11046⟩, ⟨1768,1769,11046,11047⟩, ⟨1769,1770,11047,11048⟩, ⟨1770,1771,11048,11049⟩, ⟨1771,1772,11049,11050⟩, ⟨1772,1773,11050,11050⟩, ⟨1773,1774,11050,11051⟩, ⟨1774,1775,11051,11052⟩, ⟨1775,1776,11052,11053⟩, ⟨1776,1777,11053,11054⟩, ⟨1777,1778,11054,11055⟩, ⟨1778,1779,11055,11055⟩, ⟨1779,1780,11055,11056⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1720 1780) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N111
namespace FM06.LowerSum0_112
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 112 entries 0 28 = (10350107498419039342471/4153583616000000000000 : Rat) := by
  decide +kernel
theorem s_28_28 : terms 112 entries 28 28 = (11667416975141260222552371/24952014666629120000000000 : Rat) := by
  decide +kernel
theorem s_0_56 : terms 112 entries 0 56 = (534873092373616976252718360418483/180734304034428039168000000000000 : Rat) := by
  rw [terms_split 112 entries 0 28 28, s_0_28, s_28_28]
  decide +kernel
theorem s_56_28 : terms 112 entries 56 28 = (716946395719173933056777429/4229349106563883008000000000 : Rat) := by
  decide +kernel
theorem s_84_29 : terms 112 entries 84 29 = (16744972457661549247634499/600646013047521280000000000 : Rat) := by
  decide +kernel
theorem s_56_57 : terms 112 entries 56 57 = (1249231027933573826529130508596831964689/6328577603445104586018263777280000000000 : Rat) := by
  rw [terms_split 112 entries 56 28 29, s_56_28, s_84_29]
  decide +kernel
theorem s_0_113 : terms 112 entries 0 113 = (14692239475475604528388430778724718626355785492550924585149/4654097772975746651897601999920267836944789504000000000000 : Rat) := by
  rw [terms_split 112 entries 0 56 57, s_0_56, s_56_57]
  decide +kernel
theorem cesaro : cesLo 112 = (14692239475475604528388430778724718626355785492550924585149/4654097772975746651897601999920267836944789504000000000000 : Rat) := by
  rw [ces_terms_cap 112 700 (by decide), primes_eq, entries_eq]
  exact s_0_113
end FM06.LowerSum0_112
namespace FM06.Lower.C0.N112
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨112, (11097085/1048576 : Rat), (5548543/524288 : Rat), (4831235846691/1024000000000 : Rat), (754988905837/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14692239475475604528388430778724718626355785492550924585149/4654097772975746651897601999920267836944789504000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (601413483591/80000000000 : Rat)
theorem core_eq : coreData 112 = base := by
  unfold coreData; simp only [show 112<NP by decide,ite_true,FM06.LowerSum0_112.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((366851630316+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,227592525448), (3,144581839188), (5,91679617945), (7,77509512855), (11,61636231607), (13,56584220714), (17,49285138153), (19,46531221158), (23,42142806105), (29,37351039472), (31,36071781251), (37,32879455767), (41,31151923931), (43,30380863158), (47,28988653178), (53,27201333966), (59,25695165445), (61,25241075556), (67,24008326628), (71,23272752332), (73,22928159840), (79,21972537648), (83,21393781819), (89,20599671172), (97,19656694997), (101,19226394558), (103,19023395878), (107,18627918048), (109,18440059582)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1780 1840 366851630316 weights = [1782, 1788, 1794, 1800, 1806, 1812, 1818, 1820, 1824, 1830, 1836] := by decide +kernel
theorem family (q : Nat) (lo : 1780≤q) (hi : q<1840) :
    sumDiv q (wList anchor) 0 ≤ 366851630316 ∨ Ankeny.Checker.checkGen q 112=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=366851630316) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1782.fallback
    · exact Q1788.fallback
    · exact Q1794.fallback
    · exact Q1800.fallback
    · exact Q1806.fallback
    · exact Q1812.fallback
    · exact Q1818.fallback
    · exact Q1820.fallback
    · exact Q1824.fallback
    · exact Q1830.fallback
    · exact Q1836.fallback
def rowData : List FM06.LowerRows.Row := [⟨1780,1781,11056,11057⟩, ⟨1781,1782,11057,11058⟩, ⟨1782,1783,11058,11059⟩, ⟨1783,1784,11059,11060⟩, ⟨1784,1785,11060,11060⟩, ⟨1785,1786,11060,11061⟩, ⟨1786,1787,11061,11062⟩, ⟨1787,1788,11062,11063⟩, ⟨1788,1789,11063,11064⟩, ⟨1789,1790,11064,11065⟩, ⟨1790,1791,11065,11065⟩, ⟨1791,1792,11065,11066⟩, ⟨1792,1793,11066,11067⟩, ⟨1793,1794,11067,11068⟩, ⟨1794,1795,11068,11069⟩, ⟨1795,1796,11069,11070⟩, ⟨1796,1797,11070,11070⟩, ⟨1797,1798,11070,11071⟩, ⟨1798,1799,11071,11072⟩, ⟨1799,1800,11072,11073⟩, ⟨1800,1801,11073,11074⟩, ⟨1801,1802,11074,11074⟩, ⟨1802,1803,11074,11075⟩, ⟨1803,1804,11075,11076⟩, ⟨1804,1805,11076,11077⟩, ⟨1805,1806,11077,11078⟩, ⟨1806,1807,11078,11079⟩, ⟨1807,1808,11079,11079⟩, ⟨1808,1809,11079,11080⟩, ⟨1809,1810,11080,11081⟩, ⟨1810,1811,11081,11082⟩, ⟨1811,1812,11082,11083⟩, ⟨1812,1813,11083,11083⟩, ⟨1813,1814,11083,11084⟩, ⟨1814,1815,11084,11085⟩, ⟨1815,1816,11085,11086⟩, ⟨1816,1817,11086,11087⟩, ⟨1817,1818,11087,11088⟩, ⟨1818,1819,11088,11088⟩, ⟨1819,1820,11088,11089⟩, ⟨1820,1821,11089,11090⟩, ⟨1821,1822,11090,11091⟩, ⟨1822,1823,11091,11092⟩, ⟨1823,1824,11092,11092⟩, ⟨1824,1825,11092,11093⟩, ⟨1825,1826,11093,11094⟩, ⟨1826,1827,11094,11095⟩, ⟨1827,1828,11095,11096⟩, ⟨1828,1829,11096,11096⟩, ⟨1829,1830,11096,11097⟩, ⟨1830,1831,11097,11098⟩, ⟨1831,1832,11098,11099⟩, ⟨1832,1833,11099,11100⟩, ⟨1833,1834,11100,11100⟩, ⟨1834,1835,11100,11101⟩, ⟨1835,1836,11101,11102⟩, ⟨1836,1837,11102,11103⟩, ⟨1837,1838,11103,11104⟩, ⟨1838,1839,11104,11104⟩, ⟨1839,1840,11104,11105⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1780 1840) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N112
namespace FM06.LowerSum0_113
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 113 entries 0 28 = (73155826744389512770553/29334684288000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 113 entries 28 29 = (20698949023995922808956011/44055900895767040000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 113 entries 0 57 = (1891465998198015985028237148282097/638218011121574013312000000000000 : Rat) := by
  rw [terms_split 113 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_28 : terms 113 entries 57 28 = (1834941480232449559779909037/10667777880395508480000000000 : Rat) := by
  decide +kernel
theorem s_85_29 : terms 113 entries 85 29 = (3643936993757682854405871/121201784775660544000000000 : Rat) := by
  decide +kernel
theorem s_57_57 : terms 113 entries 57 57 = (9031764823791082802700144374431982136761/44695579324331051138753987927040000000000 : Rat) := by
  rw [terms_split 113 entries 57 28 29, s_57_28, s_85_29]
  decide +kernel
theorem s_0_114 : terms 113 entries 0 114 = (26014128049090896574731947569881819409816315873686178740533/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [terms_split 113 entries 0 57 57, s_0_57, s_57_57]
  decide +kernel
theorem cesaro : cesLo 113 = (26014128049090896574731947569881819409816315873686178740533/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [ces_terms_cap 113 700 (by decide), primes_eq, entries_eq]
  exact s_0_114
end FM06.LowerSum0_113
namespace FM06.Lower.C0.N113
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨113, (11146515/1048576 : Rat), (2786629/262144 : Rat), (48402467600349/10240000000000 : Rat), (94549607631/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (26014128049090896574731947569881819409816315873686178740533/8217391380410302682256703531109222899605643968000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (241626775057/32000000000 : Rat)
theorem core_eq : coreData 113 = base := by
  unfold coreData; simp only [show 113<NP by decide,ite_true,FM06.LowerSum0_113.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((369574527166+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,228328446931), (3,145094583228), (5,91990439037), (7,77782408727), (11,61866405538), (13,56800706441), (17,49481721090), (19,46720243494), (23,42319702701), (29,37514552936), (31,36231689436), (37,33030294182), (41,31297801901), (43,30524513991), (47,29128258718), (53,27335694369), (59,25825056278), (61,25369607300), (67,24133146481), (71,23395336274), (73,23049691134), (79,22091129212), (83,21510578158), (89,20713984439), (97,19768026849), (101,19336352307), (103,19132704634), (107,18735951531), (109,18547485985), (113,18184338676)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1840 1902 369574527166 weights = [1842, 1848, 1854, 1860, 1866, 1870, 1872, 1878, 1884, 1890, 1896] := by decide +kernel
theorem family (q : Nat) (lo : 1840≤q) (hi : q<1902) :
    sumDiv q (wList anchor) 0 ≤ 369574527166 ∨ Ankeny.Checker.checkGen q 113=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=369574527166) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1842.fallback
    · exact Q1848.fallback
    · exact Q1854.fallback
    · exact Q1860.fallback
    · exact Q1866.fallback
    · exact Q1870.fallback
    · exact Q1872.fallback
    · exact Q1878.fallback
    · exact Q1884.fallback
    · exact Q1890.fallback
    · exact Q1896.fallback
def rowData : List FM06.LowerRows.Row := [⟨1840,1841,11105,11106⟩, ⟨1841,1842,11106,11107⟩, ⟨1842,1843,11107,11108⟩, ⟨1843,1844,11108,11108⟩, ⟨1844,1845,11108,11109⟩, ⟨1845,1846,11109,11110⟩, ⟨1846,1847,11110,11111⟩, ⟨1847,1848,11111,11112⟩, ⟨1848,1849,11112,11112⟩, ⟨1849,1850,11112,11113⟩, ⟨1850,1851,11113,11114⟩, ⟨1851,1852,11114,11115⟩, ⟨1852,1853,11115,11116⟩, ⟨1853,1854,11116,11116⟩, ⟨1854,1855,11116,11117⟩, ⟨1855,1856,11117,11118⟩, ⟨1856,1857,11118,11119⟩, ⟨1857,1858,11119,11120⟩, ⟨1858,1859,11120,11120⟩, ⟨1859,1860,11120,11121⟩, ⟨1860,1861,11121,11122⟩, ⟨1861,1862,11122,11123⟩, ⟨1862,1863,11123,11124⟩, ⟨1863,1864,11124,11124⟩, ⟨1864,1865,11124,11125⟩, ⟨1865,1866,11125,11126⟩, ⟨1866,1867,11126,11127⟩, ⟨1867,1868,11127,11128⟩, ⟨1868,1869,11128,11128⟩, ⟨1869,1870,11128,11129⟩, ⟨1870,1871,11129,11130⟩, ⟨1871,1872,11130,11131⟩, ⟨1872,1873,11131,11132⟩, ⟨1873,1874,11132,11132⟩, ⟨1874,1875,11132,11133⟩, ⟨1875,1876,11133,11134⟩, ⟨1876,1877,11134,11135⟩, ⟨1877,1878,11135,11135⟩, ⟨1878,1879,11135,11136⟩, ⟨1879,1880,11136,11137⟩, ⟨1880,1881,11137,11138⟩, ⟨1881,1882,11138,11139⟩, ⟨1882,1883,11139,11139⟩, ⟨1883,1884,11139,11140⟩, ⟨1884,1885,11140,11141⟩, ⟨1885,1886,11141,11142⟩, ⟨1886,1887,11142,11143⟩, ⟨1887,1888,11143,11143⟩, ⟨1888,1889,11143,11144⟩, ⟨1889,1890,11144,11145⟩, ⟨1890,1891,11145,11146⟩, ⟨1891,1892,11146,11146⟩, ⟨1892,1893,11146,11147⟩, ⟨1893,1894,11147,11148⟩, ⟨1894,1895,11148,11149⟩, ⟨1895,1896,11149,11150⟩, ⟨1896,1897,11150,11150⟩, ⟨1897,1898,11150,11151⟩, ⟨1898,1899,11151,11152⟩, ⟨1899,1900,11152,11153⟩, ⟨1900,1901,11153,11153⟩, ⟨1901,1902,11153,11154⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1840 1902) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N113
