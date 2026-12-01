"""Build the six batches in order and stop on any failed certificate."""
from run_primary import run


def main():
    for i in range(6):
        module=f'BudgetBatch{i}'
        run('build-'+module,'1200','lean','-o',module+'.olean',module+'.lean')


if __name__=='__main__':
    main()
