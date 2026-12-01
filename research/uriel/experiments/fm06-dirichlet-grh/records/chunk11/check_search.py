from pathlib import Path
from run_primary import run,check_export
def main():
    run('SearchCharacterization','300','lean','-o','SearchCharacterization.olean','SearchCharacterization.lean')
    name='FM06.Search.reaches_iff_closed'
    assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in Path('SearchCharacterization.log').read_text()
    check_export('Work-list search characterization','SearchCharacterization',[name],'search-',workers=1)
if __name__=='__main__':main()
