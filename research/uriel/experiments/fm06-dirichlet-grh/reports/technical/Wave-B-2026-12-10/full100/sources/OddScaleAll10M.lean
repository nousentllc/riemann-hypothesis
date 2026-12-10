import OddScaleB10000000Y167Batch000

import OddScaleB10000000Y167Batch001

import OddScaleB10000000Y167Batch002

import OddScaleB10000000Y167Batch003

import OddScaleB10000000Y167Batch004

import OddScaleB10000000Y167Batch005

import OddScaleB10000000Y167Batch006

import OddScaleB10000000Y167Batch007

import OddScaleB10000000Y167Batch008

import OddScaleB10000000Y167Batch009

import OddScaleB10000000Y167Batch010

import OddScaleB10000000Y167Batch011

import OddScaleB10000000Y167Batch012

import OddScaleB10000000Y167Batch013

import OddScaleB10000000Y167Batch014

import OddScaleB10000000Y167Batch015

import OddScaleB10000000Y167Batch016

import OddScaleB10000000Y167Batch017

import OddScaleB10000000Y167Batch018

import OddScaleB10000000Y167Batch019

import OddScaleB10000000Y167Batch020

import OddScaleB10000000Y167Batch021

import OddScaleB10000000Y167Batch022

import OddScaleB10000000Y167Batch023

import OddScaleB10000000Y167Batch024

import OddScaleB10000000Y167Batch025

import OddScaleB10000000Y167Batch026

import OddScaleB10000000Y167Batch027

import OddScaleB10000000Y167Batch028

import OddScaleB10000000Y167Batch029

import OddScaleB10000000Y167Batch030

import OddScaleB10000000Y167Batch031

import OddScaleB10000000Y167Batch032

import OddScaleB10000000Y167Batch033

import OddScaleB10000000Y167Batch034

import OddScaleB10000000Y167Batch035

import OddScaleB10000000Y167Batch036

import OddScaleB10000000Y167Batch037

import OddScaleB10000000Y167Batch038

import OddScaleB10000000Y167Batch039

import OddScaleB10000000Y167Batch040

import OddScaleB10000000Y167Batch041

import OddScaleB10000000Y167Batch042

import OddScaleB10000000Y167Batch043

import OddScaleB10000000Y167Batch044

import OddScaleB10000000Y167Batch045

import OddScaleB10000000Y167Batch046

import OddScaleB10000000Y167Batch047

import OddScaleB10000000Y167Batch048

import OddScaleB10000000Y167Batch049

import OddScaleB10000000Y167Batch050

import OddScaleB10000000Y167Batch051

import OddScaleB10000000Y167Batch052

import OddScaleB10000000Y167Batch053

import OddScaleB10000000Y167Batch054

import OddScaleB10000000Y167Batch055

import OddScaleB10000000Y167Batch056

import OddScaleB10000000Y167Batch057

import OddScaleB10000000Y167Batch058

import OddScaleB10000000Y167Batch059

import OddScaleB10000000Y167Batch060

import OddScaleB10000000Y167Batch061

import OddScaleB10000000Y167Batch062

import OddScaleB10000000Y167Batch063

import OddScaleB10000000Y167Batch064

import OddScaleB10000000Y167Batch065

import OddScaleB10000000Y167Batch066

import OddScaleB10000000Y167Batch067

import OddScaleB10000000Y167Batch068

import OddScaleB10000000Y167Batch069

import OddScaleB10000000Y167Batch070

import OddScaleB10000000Y167Batch071

import OddScaleB10000000Y167Batch072

import OddScaleB10000000Y167Batch073

import OddScaleB10000000Y167Batch074

import OddScaleB10000000Y167Batch075

import OddScaleB10000000Y167Batch076

import OddScaleB10000000Y167Batch077

import OddScaleB10000000Y167Batch078

import OddScaleB10000000Y167Batch079

import OddScaleB10000000Y167Batch080

import OddScaleB10000000Y167Batch081

import OddScaleB10000000Y167Batch082

import OddScaleB10000000Y167Batch083

import OddScaleB10000000Y167Batch084

import OddScaleB10000000Y167Batch085

import OddScaleB10000000Y167Batch086

import OddScaleB10000000Y167Batch087

import OddScaleB10000000Y167Batch088

import OddScaleB10000000Y167Batch089

import OddScaleB10000000Y167Batch090

import OddScaleB10000000Y167Batch091

import OddScaleB10000000Y167Batch092

import OddScaleB10000000Y167Batch093

import OddScaleB10000000Y167Batch094

import OddScaleB10000000Y167Batch095

import OddScaleB10000000Y167Batch096

import OddScaleB10000000Y167Batch097

import OddScaleB10000000Y167Batch098

import OddScaleB10000000Y167Batch099

namespace FM06.OddScale.B10000000Y167

open FM06.Obstruction FM06.OddExecution

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem completeOdd {f l : ℕ} [NeZero f] (hf : f ≤ 10000000) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l) (ho : orderOf χ = l) (hp : χ.IsPrimitive) : 10000000 < obstructionCost f 167 χ := by
  have hf3 := (conductorCandidate χ hl hl3 ho hp).1
  by_cases hcut : f < 5000002
  · by_cases hcut : f < 2500002
    · by_cases hcut : f < 1200002
      · by_cases hcut : f < 600002
        · by_cases hcut : f < 300002
          · by_cases hcut : f < 100002
            · exact FM06.OddScale.B10000000Y167Batch000.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 200002
              · exact FM06.OddScale.B10000000Y167Batch001.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch002.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 400002
            · exact FM06.OddScale.B10000000Y167Batch003.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 500002
              · exact FM06.OddScale.B10000000Y167Batch004.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch005.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 900002
          · by_cases hcut : f < 700002
            · exact FM06.OddScale.B10000000Y167Batch006.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 800002
              · exact FM06.OddScale.B10000000Y167Batch007.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch008.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 1000002
            · exact FM06.OddScale.B10000000Y167Batch009.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 1100002
              · exact FM06.OddScale.B10000000Y167Batch010.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch011.excluded (by omega) (by omega) χ hl hl3 ho hp
      · by_cases hcut : f < 1800002
        · by_cases hcut : f < 1500002
          · by_cases hcut : f < 1300002
            · exact FM06.OddScale.B10000000Y167Batch012.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 1400002
              · exact FM06.OddScale.B10000000Y167Batch013.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch014.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 1600002
            · exact FM06.OddScale.B10000000Y167Batch015.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 1700002
              · exact FM06.OddScale.B10000000Y167Batch016.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch017.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 2100002
          · by_cases hcut : f < 1900002
            · exact FM06.OddScale.B10000000Y167Batch018.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 2000002
              · exact FM06.OddScale.B10000000Y167Batch019.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch020.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 2300002
            · by_cases hcut : f < 2200002
              · exact FM06.OddScale.B10000000Y167Batch021.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch022.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 2400002
              · exact FM06.OddScale.B10000000Y167Batch023.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch024.excluded (by omega) (by omega) χ hl hl3 ho hp
    · by_cases hcut : f < 3700002
      · by_cases hcut : f < 3100002
        · by_cases hcut : f < 2800002
          · by_cases hcut : f < 2600002
            · exact FM06.OddScale.B10000000Y167Batch025.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 2700002
              · exact FM06.OddScale.B10000000Y167Batch026.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch027.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 2900002
            · exact FM06.OddScale.B10000000Y167Batch028.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 3000002
              · exact FM06.OddScale.B10000000Y167Batch029.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch030.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 3400002
          · by_cases hcut : f < 3200002
            · exact FM06.OddScale.B10000000Y167Batch031.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 3300002
              · exact FM06.OddScale.B10000000Y167Batch032.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch033.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 3500002
            · exact FM06.OddScale.B10000000Y167Batch034.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 3600002
              · exact FM06.OddScale.B10000000Y167Batch035.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch036.excluded (by omega) (by omega) χ hl hl3 ho hp
      · by_cases hcut : f < 4300002
        · by_cases hcut : f < 4000002
          · by_cases hcut : f < 3800002
            · exact FM06.OddScale.B10000000Y167Batch037.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 3900002
              · exact FM06.OddScale.B10000000Y167Batch038.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch039.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 4100002
            · exact FM06.OddScale.B10000000Y167Batch040.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 4200002
              · exact FM06.OddScale.B10000000Y167Batch041.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch042.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 4600002
          · by_cases hcut : f < 4400002
            · exact FM06.OddScale.B10000000Y167Batch043.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 4500002
              · exact FM06.OddScale.B10000000Y167Batch044.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch045.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 4800002
            · by_cases hcut : f < 4700002
              · exact FM06.OddScale.B10000000Y167Batch046.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch047.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 4900002
              · exact FM06.OddScale.B10000000Y167Batch048.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch049.excluded (by omega) (by omega) χ hl hl3 ho hp
  · by_cases hcut : f < 7500001
    · by_cases hcut : f < 6200001
      · by_cases hcut : f < 5600001
        · by_cases hcut : f < 5300001
          · by_cases hcut : f < 5100001
            · exact FM06.OddScale.B10000000Y167Batch050.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 5200001
              · exact FM06.OddScale.B10000000Y167Batch051.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch052.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 5400001
            · exact FM06.OddScale.B10000000Y167Batch053.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 5500001
              · exact FM06.OddScale.B10000000Y167Batch054.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch055.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 5900001
          · by_cases hcut : f < 5700001
            · exact FM06.OddScale.B10000000Y167Batch056.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 5800001
              · exact FM06.OddScale.B10000000Y167Batch057.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch058.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 6000001
            · exact FM06.OddScale.B10000000Y167Batch059.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 6100001
              · exact FM06.OddScale.B10000000Y167Batch060.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch061.excluded (by omega) (by omega) χ hl hl3 ho hp
      · by_cases hcut : f < 6800001
        · by_cases hcut : f < 6500001
          · by_cases hcut : f < 6300001
            · exact FM06.OddScale.B10000000Y167Batch062.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 6400001
              · exact FM06.OddScale.B10000000Y167Batch063.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch064.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 6600001
            · exact FM06.OddScale.B10000000Y167Batch065.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 6700001
              · exact FM06.OddScale.B10000000Y167Batch066.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch067.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 7100001
          · by_cases hcut : f < 6900001
            · exact FM06.OddScale.B10000000Y167Batch068.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 7000001
              · exact FM06.OddScale.B10000000Y167Batch069.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch070.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 7300001
            · by_cases hcut : f < 7200001
              · exact FM06.OddScale.B10000000Y167Batch071.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch072.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 7400001
              · exact FM06.OddScale.B10000000Y167Batch073.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch074.excluded (by omega) (by omega) χ hl hl3 ho hp
    · by_cases hcut : f < 8700001
      · by_cases hcut : f < 8100001
        · by_cases hcut : f < 7800001
          · by_cases hcut : f < 7600001
            · exact FM06.OddScale.B10000000Y167Batch075.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 7700001
              · exact FM06.OddScale.B10000000Y167Batch076.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch077.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 7900001
            · exact FM06.OddScale.B10000000Y167Batch078.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 8000001
              · exact FM06.OddScale.B10000000Y167Batch079.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch080.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 8400001
          · by_cases hcut : f < 8200001
            · exact FM06.OddScale.B10000000Y167Batch081.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 8300001
              · exact FM06.OddScale.B10000000Y167Batch082.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch083.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 8500001
            · exact FM06.OddScale.B10000000Y167Batch084.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 8600001
              · exact FM06.OddScale.B10000000Y167Batch085.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch086.excluded (by omega) (by omega) χ hl hl3 ho hp
      · by_cases hcut : f < 9300001
        · by_cases hcut : f < 9000001
          · by_cases hcut : f < 8800001
            · exact FM06.OddScale.B10000000Y167Batch087.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 8900001
              · exact FM06.OddScale.B10000000Y167Batch088.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch089.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 9100001
            · exact FM06.OddScale.B10000000Y167Batch090.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 9200001
              · exact FM06.OddScale.B10000000Y167Batch091.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch092.excluded (by omega) (by omega) χ hl hl3 ho hp
        · by_cases hcut : f < 9600001
          · by_cases hcut : f < 9400001
            · exact FM06.OddScale.B10000000Y167Batch093.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 9500001
              · exact FM06.OddScale.B10000000Y167Batch094.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch095.excluded (by omega) (by omega) χ hl hl3 ho hp
          · by_cases hcut : f < 9800001
            · by_cases hcut : f < 9700001
              · exact FM06.OddScale.B10000000Y167Batch096.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch097.excluded (by omega) (by omega) χ hl hl3 ho hp
            · by_cases hcut : f < 9900001
              · exact FM06.OddScale.B10000000Y167Batch098.excluded (by omega) (by omega) χ hl hl3 ho hp
              · exact FM06.OddScale.B10000000Y167Batch099.excluded (by omega) (by omega) χ hl hl3 ho hp

#print axioms completeOdd

end FM06.OddScale.B10000000Y167
