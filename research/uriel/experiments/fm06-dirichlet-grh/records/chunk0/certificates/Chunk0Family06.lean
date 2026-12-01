import FamilyRows
import Chunk0Lift06
namespace FM06.LowerSum0_114
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_28 : terms 114 entries 0 28 = (1295805280699048248137/519197952000000000000 : Rat) := by
  decide +kernel
theorem s_28_29 : terms 114 entries 28 29 = (27973224455326186971260497/59261034833244160000000000 : Rat) := by
  decide +kernel
theorem s_0_57 : terms 114 entries 0 57 = (67048286775030615900770527547351/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 114 entries 0 28 29, s_0_28, s_28_29]
  decide +kernel
theorem s_57_29 : terms 114 entries 57 29 = (1251677980777976191278583001/7174788662920872960000000000 : Rat) := by
  decide +kernel
theorem s_86_29 : terms 114 entries 86 29 = (1500544227193361156747374333/46056678214751006720000000000 : Rat) := by
  decide +kernel
theorem s_57_58 : terms 114 entries 57 58 = (140654230465992672096875062907152246011691/679372805729831977309060616491008000000000 : Rat) := by
  rw [terms_split 114 entries 57 29 29, s_57_29, s_86_29]
  decide +kernel
theorem s_0_115 : terms 114 entries 0 115 = (52178005566328179636754340086253963580106088193871763112841/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [terms_split 114 entries 0 57 58, s_0_57, s_57_58]
  decide +kernel
theorem cesaro : cesLo 114 = (52178005566328179636754340086253963580106088193871763112841/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [ces_terms_cap 114 700 (by decide), primes_eq, entries_eq]
  exact s_0_115
end FM06.LowerSum0_114
namespace FM06.Lower.C0.N114
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨114, (699733/65536 : Rat), (11195729/1048576 : Rat), (12123144183447/2560000000000 : Rat), (757804816259/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (52178005566328179636754340086253963580106088193871763112841/16434782760820605364513407062218445799211287936000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (303360195847/40000000000 : Rat)
theorem core_eq : coreData 114 = base := by
  unfold coreData; simp only [show 114<NP by decide,ite_true,FM06.LowerSum0_114.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((372320146542+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,229063842698), (3,145607410670), (5,92301115062), (7,78055252197), (11,62096627390), (13,57017270994), (17,49678426407), (19,46909404246), (23,42496762680), (29,37678256225), (31,36391794314), (37,33181346112), (41,31443902240), (43,30668391103), (47,29268097491), (53,27470296718), (59,25955196244), (61,25498390291), (67,24258223294), (71,23518180511), (73,23171484272), (79,22209986857), (83,21627643107), (89,20828569735), (97,19879634716), (101,19446587851), (103,19242292038), (107,18844265265), (109,18655193408), (113,18290871788)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1902 1966 372320146542 weights = [1902, 1908, 1914, 1920, 1926, 1932, 1938, 1944, 1950, 1956, 1960, 1962] := by decide +kernel
theorem family (q : Nat) (lo : 1902≤q) (hi : q<1966) :
    sumDiv q (wList anchor) 0 ≤ 372320146542 ∨ Ankeny.Checker.checkGen q 114=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=372320146542) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1902.fallback
    · exact Q1908.fallback
    · exact Q1914.fallback
    · exact Q1920.fallback
    · exact Q1926.fallback
    · exact Q1932.fallback
    · exact Q1938.fallback
    · exact Q1944.fallback
    · exact Q1950.fallback
    · exact Q1956.fallback
    · exact Q1960.fallback
    · exact Q1962.fallback
def rowData : List FM06.LowerRows.Row := [⟨1902,1903,11154,11155⟩, ⟨1903,1904,11155,11156⟩, ⟨1904,1905,11156,11157⟩, ⟨1905,1906,11157,11157⟩, ⟨1906,1907,11157,11158⟩, ⟨1907,1908,11158,11159⟩, ⟨1908,1909,11159,11160⟩, ⟨1909,1910,11160,11160⟩, ⟨1910,1911,11160,11161⟩, ⟨1911,1912,11161,11162⟩, ⟨1912,1913,11162,11163⟩, ⟨1913,1914,11163,11164⟩, ⟨1914,1915,11164,11164⟩, ⟨1915,1916,11164,11165⟩, ⟨1916,1917,11165,11166⟩, ⟨1917,1918,11166,11167⟩, ⟨1918,1919,11167,11167⟩, ⟨1919,1920,11167,11168⟩, ⟨1920,1921,11168,11169⟩, ⟨1921,1922,11169,11170⟩, ⟨1922,1923,11170,11170⟩, ⟨1923,1924,11170,11171⟩, ⟨1924,1925,11171,11172⟩, ⟨1925,1926,11172,11173⟩, ⟨1926,1927,11173,11174⟩, ⟨1927,1928,11174,11174⟩, ⟨1928,1929,11174,11175⟩, ⟨1929,1930,11175,11176⟩, ⟨1930,1931,11176,11177⟩, ⟨1931,1932,11177,11177⟩, ⟨1932,1933,11177,11178⟩, ⟨1933,1934,11178,11179⟩, ⟨1934,1935,11179,11180⟩, ⟨1935,1936,11180,11180⟩, ⟨1936,1937,11180,11181⟩, ⟨1937,1938,11181,11182⟩, ⟨1938,1939,11182,11183⟩, ⟨1939,1940,11183,11183⟩, ⟨1940,1941,11183,11184⟩, ⟨1941,1942,11184,11185⟩, ⟨1942,1943,11185,11186⟩, ⟨1943,1944,11186,11187⟩, ⟨1944,1945,11187,11187⟩, ⟨1945,1946,11187,11188⟩, ⟨1946,1947,11188,11189⟩, ⟨1947,1948,11189,11190⟩, ⟨1948,1949,11190,11190⟩, ⟨1949,1950,11190,11191⟩, ⟨1950,1951,11191,11192⟩, ⟨1951,1952,11192,11193⟩, ⟨1952,1953,11193,11193⟩, ⟨1953,1954,11193,11194⟩, ⟨1954,1955,11194,11195⟩, ⟨1955,1956,11195,11196⟩, ⟨1956,1957,11196,11196⟩, ⟨1957,1958,11196,11197⟩, ⟨1958,1959,11197,11198⟩, ⟨1959,1960,11198,11199⟩, ⟨1960,1961,11199,11199⟩, ⟨1961,1962,11199,11200⟩, ⟨1962,1963,11200,11201⟩, ⟨1963,1964,11201,11202⟩, ⟨1964,1965,11202,11202⟩, ⟨1965,1966,11202,11203⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1902 1966) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N114
namespace FM06.LowerSum0_115
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 115 entries 0 29 = (648399784828712934931/259598976000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 115 entries 29 29 = (42521775317986715295869469/89671302708198400000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 115 entries 0 58 = (8392549339037952701372534443117/2823973500537938112000000000000 : Rat) := by
  rw [terms_split 115 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 115 entries 58 29 = (960046231050739507027919983/5428294054183555200000000000 : Rat) := by
  decide +kernel
theorem s_87_29 : terms 115 entries 87 29 = (610702070026748164375701471/17422756561501203200000000000 : Rat) := by
  decide +kernel
theorem s_58_58 : terms 115 entries 58 58 = (272306007975374431187002407324117427180343/1284997905574517720239177152902400000000000 : Rat) := by
  rw [terms_split 115 entries 58 29 29, s_58_29, s_87_29]
  decide +kernel
theorem s_0_116 : terms 115 entries 0 116 = (26162575347949053614306823429880923954981307481520372149423/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [terms_split 115 entries 0 58 58, s_0_58, s_58_58]
  decide +kernel
theorem cesaro : cesLo 115 = (26162575347949053614306823429880923954981307481520372149423/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [ces_terms_cap 115 700 (by decide), primes_eq, entries_eq]
  exact s_0_116
end FM06.LowerSum0_115
namespace FM06.Lower.C0.N115
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨115, (2811181/262144 : Rat), (11244725/1048576 : Rat), (48582685867227/10240000000000 : Rat), (75921277147/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (26162575347949053614306823429880923954981307481520372149423/8217391380410302682256703531109222899605643968000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (304659846811/40000000000 : Rat)
theorem core_eq : coreData 115 = base := by
  unfold coreData; simp only [show 115<NP by decide,ite_true,FM06.LowerSum0_115.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((375090714975+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,229798700505), (3,146120313777), (5,92611641751), (7,78328039823), (11,62326894618), (13,57233912106), (17,49875252225), (19,47098701678), (23,42673984530), (29,37842148065), (31,36552094669), (37,33332610492), (41,31590223963), (43,30812493542), (47,29408168609), (53,27605140203), (59,26085584599), (61,25627423800), (67,24383556391), (71,23641284396), (73,23293538623), (79,22329109989), (83,21744976093), (89,20943426522), (97,19991518090), (101,19557100700), (103,19352157608), (107,18952858783), (109,18763181389), (113,18397686933)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1966 2031 375090714975 weights = [1968, 1974, 1980, 1986, 1992, 1998, 2002, 2004, 2010, 2016, 2022, 2028, 2030] := by decide +kernel
theorem family (q : Nat) (lo : 1966≤q) (hi : q<2031) :
    sumDiv q (wList anchor) 0 ≤ 375090714975 ∨ Ankeny.Checker.checkGen q 115=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=375090714975) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1968.fallback
    · exact Q1974.fallback
    · exact Q1980.fallback
    · exact Q1986.fallback
    · exact Q1992.fallback
    · exact Q1998.fallback
    · exact Q2002.fallback
    · exact Q2004.fallback
    · exact Q2010.fallback
    · exact Q2016.fallback
    · exact Q2022.fallback
    · exact Q2028.fallback
    · exact Q2030.fallback
def rowData : List FM06.LowerRows.Row := [⟨1966,1967,11203,11204⟩, ⟨1967,1968,11204,11205⟩, ⟨1968,1969,11205,11205⟩, ⟨1969,1970,11205,11206⟩, ⟨1970,1971,11206,11207⟩, ⟨1971,1972,11207,11208⟩, ⟨1972,1973,11208,11208⟩, ⟨1973,1974,11208,11209⟩, ⟨1974,1975,11209,11210⟩, ⟨1975,1976,11210,11211⟩, ⟨1976,1977,11211,11211⟩, ⟨1977,1978,11211,11212⟩, ⟨1978,1979,11212,11213⟩, ⟨1979,1980,11213,11214⟩, ⟨1980,1981,11214,11214⟩, ⟨1981,1982,11214,11215⟩, ⟨1982,1983,11215,11216⟩, ⟨1983,1984,11216,11217⟩, ⟨1984,1985,11217,11217⟩, ⟨1985,1986,11217,11218⟩, ⟨1986,1987,11218,11219⟩, ⟨1987,1988,11219,11220⟩, ⟨1988,1989,11220,11220⟩, ⟨1989,1990,11220,11221⟩, ⟨1990,1991,11221,11222⟩, ⟨1991,1992,11222,11223⟩, ⟨1992,1993,11223,11223⟩, ⟨1993,1994,11223,11224⟩, ⟨1994,1995,11224,11225⟩, ⟨1995,1996,11225,11226⟩, ⟨1996,1997,11226,11226⟩, ⟨1997,1998,11226,11227⟩, ⟨1998,1999,11227,11228⟩, ⟨1999,2000,11228,11228⟩, ⟨2000,2001,11228,11229⟩, ⟨2001,2002,11229,11230⟩, ⟨2002,2003,11230,11231⟩, ⟨2003,2004,11231,11231⟩, ⟨2004,2005,11231,11232⟩, ⟨2005,2006,11232,11233⟩, ⟨2006,2007,11233,11234⟩, ⟨2007,2008,11234,11234⟩, ⟨2008,2009,11234,11235⟩, ⟨2009,2010,11235,11236⟩, ⟨2010,2011,11236,11237⟩, ⟨2011,2012,11237,11237⟩, ⟨2012,2013,11237,11238⟩, ⟨2013,2014,11238,11239⟩, ⟨2014,2015,11239,11240⟩, ⟨2015,2016,11240,11240⟩, ⟨2016,2017,11240,11241⟩, ⟨2017,2018,11241,11242⟩, ⟨2018,2019,11242,11242⟩, ⟨2019,2020,11242,11243⟩, ⟨2020,2021,11243,11244⟩, ⟨2021,2022,11244,11245⟩, ⟨2022,2023,11245,11245⟩, ⟨2023,2024,11245,11246⟩, ⟨2024,2025,11246,11247⟩, ⟨2025,2026,11247,11248⟩, ⟨2026,2027,11248,11248⟩, ⟨2027,2028,11248,11249⟩, ⟨2028,2029,11249,11250⟩, ⟨2029,2030,11250,11250⟩, ⟨2030,2031,11250,11251⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1966 2031) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N115
namespace FM06.LowerSum0_116
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 116 entries 0 29 = (75271049510758224890321/30113481216000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 116 entries 29 29 = (594258123489436553584113/1247600733331456000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 116 entries 0 58 = (134461829163385219962717641981677/45183576008607009792000000000000 : Rat) := by
  rw [terms_split 116 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 116 entries 58 29 = (3925335906071987482387610861/21901986444705822720000000000 : Rat) := by
  decide +kernel
theorem s_87_30 : terms 116 entries 87 30 = (5269600438847887159769100537/140594070339766231040000000000 : Rat) := by
  decide +kernel
theorem s_58_59 : terms 116 entries 58 59 = (2247082670616100817538912573578595144710123/10369374403244803864190925199073280000000000 : Rat) := by
  rw [terms_split 116 entries 58 29 30, s_58_29, s_87_30]
  decide +kernel
theorem s_0_117 : terms 116 entries 0 117 = (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [terms_split 116 entries 0 58 59, s_0_58, s_58_59]
  decide +kernel
theorem cesaro : cesLo 116 = (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [ces_terms_cap 116 700 (by decide), primes_eq, entries_eq]
  exact s_0_117
end FM06.LowerSum0_116
namespace FM06.Lower.C0.N116
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨116, (11293509/1048576 : Rat), (5646755/524288 : Rat), (24336397500333/5120000000000 : Rat), (760620726681/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (244009468491/32000000000 : Rat)
theorem core_eq : coreData 116 = base := by
  unfold coreData; simp only [show 116<NP by decide,ite_true,FM06.LowerSum0_116.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((379806774251+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,230533052288), (3,146633308328), (5,92922031848), (7,78600781877), (11,62557214818), (13,57450636547), (17,50072204153), (19,47288140971), (23,42851372765), (29,38006232263), (31,36712594126), (37,33484090501), (41,31736770009), (43,30956824145), (47,29548474724), (53,27740227243), (59,26216223568), (61,25756709998), (67,24509147789), (71,23764649857), (73,23415856074), (79,22448500381), (83,21862578823), (89,21058556413), (97,20103678482), (101,19667892315), (103,19462302782), (107,19061733480), (109,18871451304), (113,18504785448)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2031 2048 379806774251 weights = [2034, 2040, 2046] := by decide +kernel
theorem family (q : Nat) (lo : 2031≤q) (hi : q<2048) :
    sumDiv q (wList anchor) 0 ≤ 379806774251 ∨ Ankeny.Checker.checkGen q 116=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=379806774251) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q2034.fallback
    · exact Q2040.fallback
    · exact Q2046.fallback
def rowData : List FM06.LowerRows.Row := [⟨2031,2032,11251,11252⟩, ⟨2032,2033,11252,11253⟩, ⟨2033,2034,11253,11253⟩, ⟨2034,2035,11253,11254⟩, ⟨2035,2036,11254,11255⟩, ⟨2036,2037,11255,11256⟩, ⟨2037,2038,11256,11256⟩, ⟨2038,2039,11256,11257⟩, ⟨2039,2040,11257,11258⟩, ⟨2040,2041,11258,11258⟩, ⟨2041,2042,11258,11259⟩, ⟨2042,2043,11259,11260⟩, ⟨2043,2044,11260,11261⟩, ⟨2044,2045,11261,11261⟩, ⟨2045,2046,11261,11262⟩, ⟨2046,2047,11262,11263⟩, ⟨2047,2048,11263,11264⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2031 2048) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N116
