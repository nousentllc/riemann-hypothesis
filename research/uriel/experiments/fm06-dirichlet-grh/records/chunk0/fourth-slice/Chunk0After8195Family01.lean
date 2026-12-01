import FamilyRows
import Chunk0After8195Lift01
namespace FM06.Chunk0After8195Sum_165
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 165 entries 0 20 = (609889346950635901/258658400000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 165 entries 20 21 = (391645675307290069529/807891744000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 165 entries 0 41 = (67503069533735622464563777/23746362031392000000000000 : Rat) := by
  rw [terms_split 165 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_21 : terms 165 entries 41 21 = (414065996781107675542063/1160055500665600000000000 : Rat) := by
  decide +kernel
theorem s_62_21 : terms 165 entries 62 21 = (10192890660265556546621/69527763993600000000000 : Rat) := by
  decide +kernel
theorem s_41_42 : terms 165 entries 41 42 = (576894911649086223014481407906161/1145682742468115405030400000000000 : Rat) := by
  rw [terms_split 165 entries 41 21 21, s_41_21, s_62_21]
  decide +kernel
theorem s_0_83 : terms 165 entries 0 83 = (61577554961115543608807394968390441717315767/18402189648110061226452636769152000000000000 : Rat) := by
  rw [terms_split 165 entries 0 41 42, s_0_41, s_41_42]
  decide +kernel
theorem s_83_20 : terms 165 entries 83 20 = (176990234547584167529/2037951562240000000000 : Rat) := by
  decide +kernel
theorem s_103_21 : terms 165 entries 103 21 = (2497270947041047646321/38225977011200000000000 : Rat) := by
  decide +kernel
theorem s_83_41 : terms 165 entries 83 41 = (420985151451765475024389220449/2766430737504451916800000000000 : Rat) := by
  rw [terms_split 165 entries 83 20 21, s_83_20, s_103_21]
  decide +kernel
theorem s_124_21 : terms 165 entries 124 21 = (72430772476651473181503/2230401472640000000000000 : Rat) := by
  decide +kernel
theorem s_145_21 : terms 165 entries 145 21 = (1299648075455246191619/162137369574400000000000 : Rat) := by
  decide +kernel
theorem s_124_42 : terms 165 entries 124 42 = (6499676805315714864352064678119/160525314217293008720000000000000 : Rat) := by
  rw [terms_split 165 entries 124 21 21, s_124_21, s_145_21]
  decide +kernel
theorem s_83_83 : terms 165 entries 83 83 = (2430672710672712270765385892105271563588530223971/12615970551087493713353772062387588480000000000000 : Rat) := by
  rw [terms_split 165 entries 83 41 42, s_83_41, s_124_42]
  decide +kernel
theorem s_0_166 : terms 165 entries 0 166 = (291757926204435477593986966775668210173823689975463690943346301434869708165947/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat) := by
  rw [terms_split 165 entries 0 83 83, s_0_83, s_83_83]
  decide +kernel
theorem cesaro : cesLo 165 = (291757926204435477593986966775668210173823689975463690943346301434869708165947/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat) := by
  rw [ces_terms_cap 165 700 (by decide), primes_eq, entries_eq]
  exact s_0_166
end FM06.Chunk0After8195Sum_165
namespace FM06.Lower.C0.Chunk0After8195.N165
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨165, (6734601/524288 : Rat), (13469203/1048576 : Rat), (52284091810029/10240000000000 : Rat), (102130904921/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (291757926204435477593986966775668210173823689975463690943346301434869708165947/82443708336677436486465518803103877744934852308239926956239962560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1457883468867/160000000000 : Rat)
theorem core_eq : coreData 165 = base := by
  unfold coreData; simp only [show 165<NP by decide,ite_true,FM06.Chunk0After8195Sum_165.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((503509789189+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,262515199318), (3,168811552268), (5,106405252661), (7,90425807014), (11,72520377194), (13,66819101318), (17,58578037642), (19,55467041432), (23,50507055083), (29,45086102205), (31,43637731018), (37,40020635895), (41,38061305178), (43,37186269460), (47,35605418068), (53,33573960534), (59,31860105616), (61,31342972455), (67,29938122543), (71,29099041161), (73,28705746930), (79,27614254959), (83,26952613129), (89,26043971625), (97,24963664559), (101,24470151576), (103,24237278512), (107,23783208001), (109,23567449641), (113,23151481994), (127,21846065038), (131,21510778920), (137,21036106464), (139,20885627752), (149,20170839749), (151,20035480778), (157,19648860786), (163,19279620358)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 8811 9059 503509789189 weights = [8814, 8820, 8844, 8850, 8862, 8874, 8880, 8892, 8904, 8910, 8940, 8946, 8970, 8976, 8988, 9000, 9006, 9030, 9042, 9048] := by decide +kernel
theorem family (q : Nat) (lo : 8811≤q) (hi : q<9059) :
    sumDiv q (wList anchor) 0 ≤ 503509789189 ∨ Ankeny.Checker.checkGen q 165=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=503509789189) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q8814.fallback
    · exact Q8820.fallback
    · exact Q8844.fallback
    · exact Q8850.fallback
    · exact Q8862.fallback
    · exact Q8874.fallback
    · exact Q8880.fallback
    · exact Q8892.fallback
    · exact Q8904.fallback
    · exact Q8910.fallback
    · exact Q8940.fallback
    · exact Q8946.fallback
    · exact Q8970.fallback
    · exact Q8976.fallback
    · exact Q8988.fallback
    · exact Q9000.fallback
    · exact Q9006.fallback
    · exact Q9030.fallback
    · exact Q9042.fallback
    · exact Q9048.fallback
def rowData : List FM06.LowerRows.Row := [⟨8811,8819,13419,13420⟩, ⟨8819,8827,13420,13422⟩, ⟨8827,8835,13422,13423⟩, ⟨8835,8843,13423,13424⟩, ⟨8843,8851,13424,13426⟩, ⟨8851,8859,13426,13427⟩, ⟨8859,8867,13427,13428⟩, ⟨8867,8875,13428,13430⟩, ⟨8875,8883,13430,13431⟩, ⟨8883,8891,13431,13432⟩, ⟨8891,8899,13432,13434⟩, ⟨8899,8907,13434,13435⟩, ⟨8907,8915,13435,13436⟩, ⟨8915,8923,13436,13438⟩, ⟨8923,8931,13438,13439⟩, ⟨8931,8939,13439,13440⟩, ⟨8939,8947,13440,13442⟩, ⟨8947,8955,13442,13443⟩, ⟨8955,8963,13443,13444⟩, ⟨8963,8971,13444,13446⟩, ⟨8971,8979,13446,13447⟩, ⟨8979,8987,13447,13448⟩, ⟨8987,8995,13448,13450⟩, ⟨8995,9003,13450,13451⟩, ⟨9003,9011,13451,13452⟩, ⟨9011,9019,13452,13454⟩, ⟨9019,9027,13454,13455⟩, ⟨9027,9035,13455,13456⟩, ⟨9035,9043,13456,13458⟩, ⟨9043,9051,13458,13459⟩, ⟨9051,9059,13459,13460⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 8811 9059) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N165
namespace FM06.Chunk0After8195Sum_166
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 166 entries 0 20 = (294608957673670406119/124908492800000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 166 entries 20 21 = (47342663844898962925337/97534566912000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 166 entries 0 41 = (8153251572171631333192475371/2866833525244416000000000000 : Rat) := by
  rw [terms_split 166 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_21 : terms 166 entries 41 21 = (2505953616167407436095293/7002516840381440000000000 : Rat) := by
  decide +kernel
theorem s_62_21 : terms 166 entries 62 21 = (1931808570978962005703/13115464571520000000000 : Rat) := by
  decide +kernel
theorem s_41_42 : terms 166 entries 41 42 = (873386067797241090086718045822839/1728939411360974156682240000000000 : Rat) := by
  rw [terms_split 166 entries 41 21 21, s_41_21, s_62_21]
  decide +kernel
theorem s_0_83 : terms 166 entries 0 83 = (1860156074466491027426292682680662959664557369/555411542106594575198388673396224000000000000 : Rat) := by
  rw [terms_split 166 entries 0 41 42, s_0_41, s_41_42]
  decide +kernel
theorem s_83_21 : terms 166 entries 83 21 = (15965712726813660361761/152661098844160000000000 : Rat) := by
  decide +kernel
theorem s_104_21 : terms 166 entries 104 21 = (604061205662833045239/12321382881280000000000 : Rat) := by
  decide +kernel
theorem s_83_42 : terms 166 entries 83 42 = (339957062906170324114110308271/2213144590003561533440000000000 : Rat) := by
  rw [terms_split 166 entries 83 21 21, s_83_21, s_104_21]
  decide +kernel
theorem s_125_21 : terms 166 entries 125 21 = (279981864098607001007817/8414696464960000000000000 : Rat) := by
  decide +kernel
theorem s_146_21 : terms 166 entries 146 21 = (4282944589319005097919/489360060897280000000000 : Rat) := by
  decide +kernel
theorem s_125_42 : terms 166 entries 125 42 = (814437221201009441449579750591737/19379783389142283234560000000000000 : Rat) := by
  rw [terms_split 166 entries 125 21 21, s_125_21, s_146_21]
  decide +kernel
theorem s_83_84 : terms 166 entries 83 84 = (9872413369174917517736181823141430643148703327559/50463882204349974853415088249550353920000000000000 : Rat) := by
  rw [terms_split 166 entries 83 42 42, s_83_42, s_125_42]
  decide +kernel
theorem s_0_167 : terms 166 entries 0 167 = (584490007043429176382910873560984977994465712945673500893503005418801264122269/164887416673354872972931037606207755489869704616479853912479925120000000000000 : Rat) := by
  rw [terms_split 166 entries 0 83 84, s_0_83, s_83_84]
  decide +kernel
theorem cesaro : cesLo 166 = (584490007043429176382910873560984977994465712945673500893503005418801264122269/164887416673354872972931037606207755489869704616479853912479925120000000000000 : Rat) := by
  rw [ces_terms_cap 166 700 (by decide), primes_eq, entries_eq]
  exact s_0_167
end FM06.Chunk0After8195Sum_166
namespace FM06.Lower.C0.Chunk0After8195.N166
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨166, (3377489/262144 : Rat), (13509957/1048576 : Rat), (408956836377/80000000000 : Rat), (818021977591/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (584490007043429176382910873560984977994465712945673500893503005418801264122269/164887416673354872972931037606207755489869704616479853912479925120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1462215638747/160000000000 : Rat)
theorem core_eq : coreData 166 = base := by
  unfold coreData; simp only [show 166<NP by decide,ite_true,FM06.Chunk0After8195Sum_166.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((506007400515+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,263106733050), (3,169219967162), (5,106654245114), (7,90643946625), (11,72703963179), (13,66991677662), (17,58734674512), (19,55617648547), (23,50648028847), (29,45216498913), (31,43765291170), (37,40141082400), (41,38177878319), (43,37301106810), (47,35717109768), (53,33681588749), (59,31964282962), (61,31446104118), (67,30038400963), (71,29197606242), (73,28803506338), (79,27709769022), (83,27046758902), (89,26136228620), (97,25053659909), (101,24559107289), (103,24325742571), (107,23870709648), (109,23654492892), (113,23237638756), (127,21929415603), (131,21593402434), (137,21117696170), (139,20966888732), (149,20250529584), (151,20114871324), (157,19727394418), (163,19357330600)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 9059 9309 506007400515 weights = [9060, 9072, 9078, 9090, 9100, 9102, 9108, 9114, 9120, 9150, 9156, 9174, 9180, 9198, 9204, 9210, 9222, 9240, 9246, 9270, 9282, 9300, 9306] := by decide +kernel
theorem family (q : Nat) (lo : 9059≤q) (hi : q<9309) :
    sumDiv q (wList anchor) 0 ≤ 506007400515 ∨ Ankeny.Checker.checkGen q 166=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=506007400515) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q9060.fallback
    · exact Q9072.fallback
    · exact Q9078.fallback
    · exact Q9090.fallback
    · exact Q9100.fallback
    · exact Q9102.fallback
    · exact Q9108.fallback
    · exact Q9114.fallback
    · exact Q9120.fallback
    · exact Q9150.fallback
    · exact Q9156.fallback
    · exact Q9174.fallback
    · exact Q9180.fallback
    · exact Q9198.fallback
    · exact Q9204.fallback
    · exact Q9210.fallback
    · exact Q9222.fallback
    · exact Q9240.fallback
    · exact Q9246.fallback
    · exact Q9270.fallback
    · exact Q9282.fallback
    · exact Q9300.fallback
    · exact Q9306.fallback
def rowData : List FM06.LowerRows.Row := [⟨9059,9067,13460,13461⟩, ⟨9067,9075,13461,13463⟩, ⟨9075,9083,13463,13464⟩, ⟨9083,9091,13464,13465⟩, ⟨9091,9099,13465,13467⟩, ⟨9099,9107,13467,13468⟩, ⟨9107,9115,13468,13469⟩, ⟨9115,9123,13469,13471⟩, ⟨9123,9131,13471,13472⟩, ⟨9131,9139,13472,13473⟩, ⟨9139,9147,13473,13474⟩, ⟨9147,9155,13474,13476⟩, ⟨9155,9163,13476,13477⟩, ⟨9163,9171,13477,13478⟩, ⟨9171,9179,13478,13480⟩, ⟨9179,9187,13480,13481⟩, ⟨9187,9195,13481,13482⟩, ⟨9195,9203,13482,13483⟩, ⟨9203,9211,13483,13485⟩, ⟨9211,9219,13485,13486⟩, ⟨9219,9228,13486,13487⟩, ⟨9228,9237,13487,13489⟩, ⟨9237,9246,13489,13490⟩, ⟨9246,9255,13490,13492⟩, ⟨9255,9264,13492,13493⟩, ⟨9264,9273,13493,13495⟩, ⟨9273,9282,13495,13496⟩, ⟨9282,9291,13496,13497⟩, ⟨9291,9300,13497,13499⟩, ⟨9300,9309,13499,13500⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 9059 9309) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N166
namespace FM06.Chunk0After8195Sum_167
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 167 entries 0 21 = (148235514405517789879/62830476800000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 167 entries 21 21 = (1115059586931979271155927/2011503553152000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 167 entries 0 42 = (172266087873016851660927219641/59124123937796736000000000000 : Rat) := by
  rw [terms_split 167 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 167 entries 42 21 = (1996197465110455098789/6872878709043200000000 : Rat) := by
  decide +kernel
theorem s_63_21 : terms 167 entries 63 21 = (3062078105457848365770827/17522260667550720000000000 : Rat) := by
  decide +kernel
theorem s_42_42 : terms 167 entries 42 42 = (3276056309880120378004436293933133/7042265407250797174778880000000000 : Rat) := by
  rw [terms_split 167 entries 42 21 21, s_42_21, s_63_21]
  decide +kernel
theorem s_0_84 : terms 167 entries 0 84 = (612108246695054148369295948753559964879502129/181159624085549402457286930580409000000000000 : Rat) := by
  rw [terms_split 167 entries 0 42 42, s_0_42, s_42_42]
  decide +kernel
theorem s_84_21 : terms 167 entries 84 21 = (6037560654867334255533/76790372008960000000000 : Rat) := by
  decide +kernel
theorem s_105_21 : terms 167 entries 105 21 = (2559376376333890824387/48420344060000000000000 : Rat) := by
  decide +kernel
theorem s_84_42 : terms 167 entries 84 42 = (18296266026999203714519007576141/139154799145555262080000000000000 : Rat) := by
  rw [terms_split 167 entries 84 21 21, s_84_21, s_105_21]
  decide +kernel
theorem s_126_21 : terms 167 entries 126 21 = (4175098831669640771979/135446198520320000000000 : Rat) := by
  decide +kernel
theorem s_147_21 : terms 167 entries 147 21 = (4666944952272271620981/492308013071360000000000 : Rat) := by
  decide +kernel
theorem s_126_42 : terms 167 entries 126 42 = (6286383239812670338127327337393/155972232577675243381760000000000 : Rat) := by
  rw [terms_split 167 entries 126 21 21, s_126_21, s_147_21]
  decide +kernel
theorem s_84_84 : terms 167 entries 84 84 = (2180301422830660024245670083473873445946421341977/12691970373684406326084818882040525760000000000000 : Rat) := by
  rw [terms_split 167 entries 84 42 42, s_84_42, s_126_42]
  decide +kernel
theorem s_0_168 : terms 167 entries 0 168 = (48885283345477389476555355493138251668400399503030292142669359162767507996915399/13768099292225131893239741640118347583404120335476067801692073747520000000000000 : Rat) := by
  rw [terms_split 167 entries 0 84 84, s_0_84, s_84_84]
  decide +kernel
theorem cesaro : cesLo 167 = (48885283345477389476555355493138251668400399503030292142669359162767507996915399/13768099292225131893239741640118347583404120335476067801692073747520000000000000 : Rat) := by
  rw [ces_terms_cap 167 700 (by decide), primes_eq, entries_eq]
  exact s_0_168
end FM06.Chunk0After8195Sum_167
namespace FM06.Lower.C0.Chunk0After8195.N167
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨167, (3387647/262144 : Rat), (13550589/1048576 : Rat), (1310048170767/256000000000 : Rat), (818888411567/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (48885283345477389476555355493138251668400399503030292142669359162767507996915399/13768099292225131893239741640118347583404120335476067801692073747520000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1466547808627/160000000000 : Rat)
theorem core_eq : coreData 167 = base := by
  unfold coreData; simp only [show 167<NP by decide,ite_true,FM06.Chunk0After8195Sum_167.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((508508269005+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,263667487360), (3,169601435833), (5,106889166977), (7,90848832217), (11,72875307048), (13,67152364172), (17,58879965148), (19,55757127479), (23,50778241143), (29,45336564139), (31,43882641522), (37,40251635384), (41,38284738798), (43,37406314194), (47,35819324988), (53,33779946428), (59,32059370643), (61,31540202781), (67,30129802367), (71,29287390713), (73,28892530960), (79,27796678397), (83,27132380753), (89,26220075136), (97,25135383822), (101,24639856897), (103,24406031094), (107,23950097511), (109,23733451642), (113,23315768334), (127,22004924987), (131,21668233988), (137,21191564422), (139,21040450688), (149,20322629904), (151,20186693547), (157,19798420174), (163,19427592123), (167,19194783468)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 9309 9561 508508269005 weights = [9310, 9324, 9330, 9348, 9360, 9366, 9372, 9384, 9390, 9408, 9420, 9438, 9450, 9462, 9480, 9486, 9492, 9510, 9516, 9520, 9534, 9540, 9546] := by decide +kernel
theorem family (q : Nat) (lo : 9309≤q) (hi : q<9561) :
    sumDiv q (wList anchor) 0 ≤ 508508269005 ∨ Ankeny.Checker.checkGen q 167=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=508508269005) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q9310.fallback
    · exact Q9324.fallback
    · exact Q9330.fallback
    · exact Q9348.fallback
    · exact Q9360.fallback
    · exact Q9366.fallback
    · exact Q9372.fallback
    · exact Q9384.fallback
    · exact Q9390.fallback
    · exact Q9408.fallback
    · exact Q9420.fallback
    · exact Q9438.fallback
    · exact Q9450.fallback
    · exact Q9462.fallback
    · exact Q9480.fallback
    · exact Q9486.fallback
    · exact Q9492.fallback
    · exact Q9510.fallback
    · exact Q9516.fallback
    · exact Q9520.fallback
    · exact Q9534.fallback
    · exact Q9540.fallback
    · exact Q9546.fallback
def rowData : List FM06.LowerRows.Row := [⟨9309,9318,13500,13502⟩, ⟨9318,9327,13502,13503⟩, ⟨9327,9336,13503,13505⟩, ⟨9336,9345,13505,13506⟩, ⟨9345,9354,13506,13507⟩, ⟨9354,9363,13507,13509⟩, ⟨9363,9372,13509,13510⟩, ⟨9372,9381,13510,13512⟩, ⟨9381,9390,13512,13513⟩, ⟨9390,9399,13513,13515⟩, ⟨9399,9408,13515,13516⟩, ⟨9408,9417,13516,13517⟩, ⟨9417,9426,13517,13519⟩, ⟨9426,9435,13519,13520⟩, ⟨9435,9444,13520,13522⟩, ⟨9444,9453,13522,13523⟩, ⟨9453,9462,13523,13524⟩, ⟨9462,9471,13524,13526⟩, ⟨9471,9480,13526,13527⟩, ⟨9480,9489,13527,13529⟩, ⟨9489,9498,13529,13530⟩, ⟨9498,9507,13530,13531⟩, ⟨9507,9516,13531,13533⟩, ⟨9516,9525,13533,13534⟩, ⟨9525,9534,13534,13536⟩, ⟨9534,9543,13536,13537⟩, ⟨9543,9552,13537,13538⟩, ⟨9552,9561,13538,13540⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 9309 9561) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After8195.N167
